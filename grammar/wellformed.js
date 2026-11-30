// Well-formedness checks for the combined grammar.

/**
 * @typedef {import('./parse-notation.js').Production} Production
 * @typedef {import('./parse-notation.js').Expr} Expr
 * @typedef {import('./parse-notation.js').Loc} Loc
 * @typedef {{ level: 'error' | 'warning', code: string, message: string, loc?: Loc }} Diagnostic
 */

export const START_SYMBOL = 'Component';

/** Nonterminals exempt from the PascalCase rule. */
const SPECIAL_NAMES = new Set(['_', '__']);

/**
 * Top-level nonterminals of the registry (CONTRIBUTING.md 5.1); these are not
 * helpers and are exempt from the helper prefix rule.
 */
export const REGISTRY = new Set([
	'_', '__', 'Identifier', 'LineTerminator',
	'Component', 'ScriptElement', 'StyleElement', 'SvelteOptionsElement',
	'Fragment', 'Node', 'Text', 'Comment', 'Element', 'RegularElement', 'ElementName', 'StartTag',
	'EndTag', 'Attribute', 'AttributeValue', 'ExpressionTag', 'SpreadAttribute',
	'Block', 'IfBlock', 'EachBlock', 'AwaitBlock', 'KeyBlock',
	'SnippetBlock', 'SpecialTag', 'RenderTag', 'HtmlTag', 'ConstTag', 'DebugTag', 'DeclarationTag',
	'Directive', 'BindDirective', 'OnDirective', 'ClassDirective', 'StyleDirective', 'UseDirective',
	'TransitionDirective', 'AnimateDirective', 'LetDirective', 'AttachTag',
	'ComponentElement', 'SpecialElement'
]);

/**
 * @param {Expr} e
 * @param {(e: Expr) => void} visit
 */
export function walkExpr(e, visit) {
	visit(e);
	switch (e.type) {
		case 'choice':
			e.alts.forEach((x) => walkExpr(x, visit));
			break;
		case 'seq':
			e.items.forEach((x) => walkExpr(x, visit));
			break;
		case 'opt':
		case 'star':
		case 'plus':
		case 'and':
		case 'not':
		case 'capture':
			walkExpr(e.expr, visit);
			break;
	}
}

/**
 * @param {Production[]} productions
 * @param {Record<string, { nullable: boolean }>} externals
 * @param {{ allowIncomplete?: boolean, start?: string }} [opts]
 */
export function checkGrammar(productions, externals, opts = {}) {
	const start = opts.start ?? START_SYMBOL;
	/** @type {Diagnostic[]} */
	const diagnostics = [];
	/** @param {Diagnostic['level']} level @param {string} code @param {string} message @param {Loc} [loc] */
	const report = (level, code, message, loc) => diagnostics.push({ level, code, message, loc });

	// ---- definitions ----------------------------------------------------------
	/** @type {Map<string, Production>} */
	const defs = new Map();
	for (const p of productions) {
		const prev = defs.get(p.name);
		if (prev) {
			report(
				'error',
				'duplicate-definition',
				`${p.name} is defined more than once (first definition at ${prev.loc.file}:${prev.loc.line})`,
				p.loc
			);
		} else {
			defs.set(p.name, p);
		}
	}

	// ---- naming ---------------------------------------------------------------
	for (const p of defs.values()) {
		if (!SPECIAL_NAMES.has(p.name) && !/^[A-Z][A-Za-z0-9]*$/.test(p.name)) {
			report('error', 'naming', `nonterminal name ${p.name} is not PascalCase`, p.loc);
		}
	}

	// ---- references -----------------------------------------------------------
	/** @type {Map<string, Set<string>>} rule -> referenced rules */
	const refs = new Map();
	/** @type {Map<string, Set<string>>} rule -> files referencing it */
	const referencedFrom = new Map();
	for (const p of defs.values()) {
		const set = new Set();
		walkExpr(p.expr, (e) => {
			if (e.type === 'ref') {
				set.add(e.name);
				if (!referencedFrom.has(e.name)) referencedFrom.set(e.name, new Set());
				/** @type {Set<string>} */ (referencedFrom.get(e.name)).add(p.loc.file);
				if (!defs.has(e.name)) {
					report(
						opts.allowIncomplete ? 'warning' : 'error',
						'undefined-nonterminal',
						`${e.name} is referenced by ${p.name} but not defined`,
						e.loc
					);
				}
			} else if (e.type === 'ext') {
				if (!(e.name in externals)) {
					report(
						'error',
						'unknown-external',
						`external nonterminal @${e.name} has no implementation in grammar/externals.js (see grammar/EXTERNALS.md for the defined externals)`,
						e.loc
					);
				}
			} else if (e.type === 'lit' && e.value === '') {
				report('warning', 'empty-literal', `empty literal "" in ${p.name}`, e.loc);
			}
		});
		refs.set(p.name, set);
	}

	// ---- helper prefix rule (warning) -------------------------------------------
	for (const p of defs.values()) {
		if (REGISTRY.has(p.name)) continue;
		const files = referencedFrom.get(p.name);
		const crossFile = files && [...files].some((f) => f !== p.loc.file);
		if (crossFile) continue; // used from other chapters: a top-level nonterminal
		const sameFile = [...defs.values()].filter((q) => q.loc.file === p.loc.file && q.name !== p.name);
		const prefixed = sameFile.some((q) => p.name.startsWith(q.name) && /^[A-Z]/.test(p.name.slice(q.name.length)));
		if (!prefixed) {
			report(
				'warning',
				'helper-prefix',
				`helper nonterminal ${p.name} is not prefixed with the name of a construct defined in the same clause`,
				p.loc
			);
		}
	}

	// ---- nullability -------------------------------------------------------------
	/** @type {Map<string, boolean>} */
	const nullable = new Map([...defs.keys()].map((k) => [k, false]));
	/** @param {Expr} e @returns {boolean} */
	const isNullable = (e) => {
		switch (e.type) {
			case 'lit':
				return e.cps.length === 0;
			case 'class':
			case 'any':
				return false;
			case 'backref':
				return true; // the captured text may be empty (conservative)
			case 'capture':
				return isNullable(e.expr);
			case 'ref':
				return nullable.get(e.name) ?? false;
			case 'ext':
				return externals[e.name]?.nullable ?? false;
			case 'seq':
				return e.items.every(isNullable);
			case 'choice':
				return e.alts.some(isNullable);
			case 'opt':
			case 'star':
			case 'and':
			case 'not':
				return true;
			case 'plus':
				return isNullable(e.expr);
		}
	};
	for (let changed = true; changed; ) {
		changed = false;
		for (const p of defs.values()) {
			if (!nullable.get(p.name) && isNullable(p.expr)) {
				nullable.set(p.name, true);
				changed = true;
			}
		}
	}

	// ---- repetition of nullable expressions ------------------------------------
	for (const p of defs.values()) {
		walkExpr(p.expr, (e) => {
			if ((e.type === 'star' || e.type === 'plus') && isNullable(e.expr)) {
				report(
					'error',
					'nullable-repetition',
					`the operand of '${e.type === 'star' ? '*' : '+'}' in ${p.name} can match the empty string (infinite loop in PEG)`,
					e.loc
				);
			}
		});
	}

	// ---- left recursion ----------------------------------------------------------
	/** @param {Expr} e @param {Set<string>} out */
	const firstCalls = (e, out) => {
		switch (e.type) {
			case 'ref':
				out.add(e.name);
				break;
			case 'seq':
				for (const item of e.items) {
					firstCalls(item, out);
					if (!isNullable(item)) break;
				}
				break;
			case 'choice':
				e.alts.forEach((a) => firstCalls(a, out));
				break;
			case 'opt':
			case 'star':
			case 'plus':
			case 'and':
			case 'not':
			case 'capture':
				firstCalls(e.expr, out);
				break;
		}
	};
	/** @type {Map<string, string[]>} */
	const graph = new Map();
	for (const p of defs.values()) {
		const out = new Set();
		firstCalls(p.expr, out);
		graph.set(p.name, [...out].filter((x) => defs.has(x)));
	}
	for (const cycle of findCycles(graph)) {
		const p = /** @type {Production} */ (defs.get(cycle[0]));
		report(
			'error',
			'left-recursion',
			`left recursion: ${[...cycle, cycle[0]].join(' -> ')}`,
			p.loc
		);
	}

	// ---- captures and back-references ---------------------------------------------
	// `$=x` sees the captures of the current production invocation and of its
	// callers (dynamic scope). Statically, the names that can be in scope when a
	// rule R runs are the captures of every rule that calls R, plus whatever is
	// in scope for those callers (order within a production is ignored, so this
	// over-approximates). A `$=x` whose name can never be in scope always fails.
	/** @type {Map<string, Set<string>>} */
	const captures = new Map();
	/** @type {Set<string>} */
	const backrefNames = new Set();
	for (const p of defs.values()) {
		const set = new Set();
		walkExpr(p.expr, (e) => {
			if (e.type === 'capture') set.add(e.name);
			else if (e.type === 'backref') backrefNames.add(e.name);
		});
		captures.set(p.name, set);
	}
	if (backrefNames.size > 0 || [...captures.values()].some((s) => s.size > 0)) {
		/** @type {Map<string, Set<string>>} names possibly in scope on entry */
		const scope = new Map([...defs.keys()].map((k) => [k, new Set()]));
		for (let changed = true; changed; ) {
			changed = false;
			for (const p of defs.values()) {
				const outgoing = new Set([
					.../** @type {Set<string>} */ (scope.get(p.name)),
					.../** @type {Set<string>} */ (captures.get(p.name))
				]);
				for (const callee of refs.get(p.name) ?? []) {
					const s = scope.get(callee);
					if (!s) continue;
					for (const x of outgoing) {
						if (!s.has(x)) {
							s.add(x);
							changed = true;
						}
					}
				}
			}
		}
		for (const p of defs.values()) {
			const own = /** @type {Set<string>} */ (captures.get(p.name));
			const outer = /** @type {Set<string>} */ (scope.get(p.name));
			walkExpr(p.expr, (e) => {
				if (e.type === 'backref' && !own.has(e.name) && !outer.has(e.name)) {
					report(
						'warning',
						'backref-without-capture',
						`$=${e.name} in ${p.name} can never see a capture $${e.name}:... (not captured in ${p.name} or in any production that can call it), so it always fails`,
						e.loc
					);
				} else if (e.type === 'capture' && !backrefNames.has(e.name)) {
					report('warning', 'unused-capture', `capture $${e.name}: in ${p.name} is never referenced by $=${e.name}`, e.loc);
				}
			});
		}
	}

	// ---- reachability ------------------------------------------------------------
	let reachable = null;
	if (defs.has(start)) {
		reachable = new Set([start]);
		const queue = [start];
		while (queue.length) {
			const r = /** @type {string} */ (queue.pop());
			for (const x of refs.get(r) ?? []) {
				if (defs.has(x) && !reachable.has(x)) {
					reachable.add(x);
					queue.push(x);
				}
			}
		}
		for (const p of defs.values()) {
			if (!reachable.has(p.name)) {
				report(
					opts.allowIncomplete ? 'warning' : 'error',
					'unreachable',
					`${p.name} is not reachable from the start symbol ${start}`,
					p.loc
				);
			}
		}
	}

	return { defs, diagnostics, nullable, reachable, hasStart: defs.has(start) };
}

/**
 * Elementary cycles reported once per strongly connected component (Tarjan),
 * as a concrete cycle path through the component.
 * @param {Map<string, string[]>} graph
 * @returns {string[][]}
 */
function findCycles(graph) {
	let index = 0;
	/** @type {Map<string, number>} */ const idx = new Map();
	/** @type {Map<string, number>} */ const low = new Map();
	/** @type {string[]} */ const stack = [];
	const onStack = new Set();
	/** @type {string[][]} */ const sccs = [];

	/** @param {string} v */
	const strong = (v) => {
		idx.set(v, index);
		low.set(v, index);
		index++;
		stack.push(v);
		onStack.add(v);
		for (const w of graph.get(v) ?? []) {
			if (!idx.has(w)) {
				strong(w);
				low.set(v, Math.min(/** @type {number} */ (low.get(v)), /** @type {number} */ (low.get(w))));
			} else if (onStack.has(w)) {
				low.set(v, Math.min(/** @type {number} */ (low.get(v)), /** @type {number} */ (idx.get(w))));
			}
		}
		if (low.get(v) === idx.get(v)) {
			/** @type {string[]} */
			const scc = [];
			let w;
			do {
				w = /** @type {string} */ (stack.pop());
				onStack.delete(w);
				scc.push(w);
			} while (w !== v);
			sccs.push(scc);
		}
	};
	for (const v of graph.keys()) if (!idx.has(v)) strong(v);

	/** @type {string[][]} */
	const cycles = [];
	for (const scc of sccs) {
		const members = new Set(scc);
		const first = scc[scc.length - 1];
		if (scc.length === 1 && !(graph.get(first) ?? []).includes(first)) continue;
		// BFS from `first` back to itself inside the component
		/** @type {Map<string, string>} */
		const prev = new Map();
		const queue = [first];
		let found = false;
		while (queue.length && !found) {
			const v = /** @type {string} */ (queue.shift());
			for (const w of graph.get(v) ?? []) {
				if (!members.has(w)) continue;
				if (w === first) {
					prev.set('$end', v);
					found = true;
					break;
				}
				if (!prev.has(w)) {
					prev.set(w, v);
					queue.push(w);
				}
			}
		}
		const path = [];
		let v = prev.get('$end');
		while (v && v !== first) {
			path.unshift(v);
			v = prev.get(v);
		}
		cycles.push([first, ...path]);
	}
	return cycles;
}
