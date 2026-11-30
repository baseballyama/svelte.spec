// A packrat PEG interpreter for the grammar notation.
//
// Operates on code points. Every nonterminal match produces a parse-tree node
// { name, start, end, children } (code point offsets); nonterminals whose name
// starts with `_` (the white space helpers) produce no node. External
// nonterminals are delegated to grammar/externals.js and memoized. Captures
// (`$name:e`) and back-references (`$=name`) use a dynamically scoped capture
// environment; see "capture environment" below.

import { show } from './parse-notation.js';

/**
 * @typedef {import('./parse-notation.js').Production} Production
 * @typedef {import('./parse-notation.js').Expr} Expr
 * @typedef {import('./externals.js').External} External
 * @typedef {import('./externals.js').ExternalContext} ExternalContext
 * @typedef {{ name: string, start: number, end: number, children: Node[] }} Node
 * @typedef {{ name: string, start: number, end: number, text: string | null, next: Binding | null }} Binding
 * @typedef {{
 *   ok: boolean,          // matched (and, if requireEnd, consumed the whole input)
 *   end: number,          // end of the match in code points, -1 on failure
 *   tree: Node | null,
 *   failure: { pos: number, expected: string[], rules: string[], starts: number[] }, // rules: innermost last, with their start offsets
 *   length: number,       // input length in code points
 *   cpToU16: Int32Array,  // code point offset -> UTF-16 offset
 * }} ParseResult
 */

/**
 * @param {Production[]} productions
 * @param {Record<string, External>} externals
 */
export function compileGrammar(productions, externals) {
	/** @type {Map<string, Production>} */
	const rules = new Map();
	for (const p of productions) if (!rules.has(p.name)) rules.set(p.name, p);
	const names = [...rules.keys()];
	const ids = new Map(names.map((n, i) => [n, i]));

	// ---- capture environment ----------------------------------------------------
	// `env` is an immutable linked list of bindings, newest first. `$name:e`
	// pushes a binding on success; every compiled expression leaves `env`
	// unchanged when it fails (so captures in a failed alternative, a failed
	// repetition step or a lookahead never leak), and a nonterminal restores
	// `env` on return (a callee's captures are invisible to its caller). Lookup
	// walks the list, so it finds the most recent capture of the current
	// invocation first and then those of its callers (dynamic scope).
	//
	// Memoization: a rule's result depends on `env` only through the `$=` names
	// it can reach (directly or through the rules it calls). Rules that reach
	// none are memoized per position as before; the others are memoized per
	// position plus the visible text of each reachable `$=` name.
	/** @type {Map<string, Set<string>>} */
	const backrefDeps = new Map();
	/** @type {Map<string, Set<string>>} */
	const calls = new Map();
	for (const [name, p] of rules) {
		const deps = new Set();
		const callees = new Set();
		walk(p.expr, (e) => {
			if (e.type === 'backref') deps.add(e.name);
			else if (e.type === 'ref') callees.add(e.name);
		});
		backrefDeps.set(name, deps);
		calls.set(name, callees);
	}
	for (let changed = true; changed; ) {
		changed = false;
		for (const [name, deps] of backrefDeps) {
			for (const c of /** @type {Set<string>} */ (calls.get(name))) {
				for (const x of backrefDeps.get(c) ?? []) {
					if (!deps.has(x)) {
						deps.add(x);
						changed = true;
					}
				}
			}
		}
	}

	// ---- per-parse state ---------------------------------------------------
	/** @type {Int32Array} */ let cps = new Int32Array(0);
	let n = 0;
	/** @type {Int32Array} */ let cpToU16 = new Int32Array(1);
	/** @type {Int32Array} */ let u16ToCp = new Int32Array(1);
	/** @type {Array<Map<number | string, Node | null> | undefined>} */ let memo = [];
	/** @type {Binding | null} */ let env = null;
	/** @type {Map<string, number>} */ let extMemo = new Map();
	/** @type {Node[]} */ let children = [];
	let maxFail = -1;
	/** @type {Set<string>} */ let expected = new Set();
	/** @type {string[]} */ let failRules = [];
	/** @type {number[]} */ let failStarts = [];
	let pred = 0;
	/** @type {number[]} */ const ruleStack = [];
	/** @type {number[]} */ const ruleStarts = [];
	/** @type {ExternalContext} */ let ctx = { source: '', ts: false, lfOnly: true, error: null };

	/** @param {number} pos @param {string} desc */
	function fail(pos, desc) {
		if (pred > 0) return;
		if (pos > maxFail) {
			maxFail = pos;
			expected = new Set([desc]);
			failRules = ruleStack.slice(-8).map((i) => names[i]);
			failStarts = ruleStarts.slice(-8);
		} else if (pos === maxFail) {
			expected.add(desc);
		}
	}

	/** @param {string} name @returns {Binding | null} */
	function lookup(name) {
		for (let b = env; b; b = b.next) if (b.name === name) return b;
		return null;
	}

	/** @param {Binding} b */
	function bindingText(b) {
		if (b.text === null) b.text = ctx.source.slice(cpToU16[b.start], cpToU16[b.end]);
		return b.text;
	}

	/** @type {Array<(pos: number) => number>} */
	const ruleFns = new Array(names.length);

	/**
	 * @param {Expr} e
	 * @returns {(pos: number) => number}
	 */
	function compile(e) {
		switch (e.type) {
			case 'lit': {
				const lit = e.cps;
				const len = lit.length;
				const desc = show(e);
				if (e.ci) {
					const lower = lit.map(lowerAscii);
					return (pos) => {
						if (pos + len > n) return fail(pos, desc), -1;
						for (let k = 0; k < len; k++) {
							if (lowerAscii(cps[pos + k]) !== lower[k]) return fail(pos, desc), -1;
						}
						return pos + len;
					};
				}
				if (len === 1) {
					const c = lit[0];
					return (pos) => (pos < n && cps[pos] === c ? pos + 1 : (fail(pos, desc), -1));
				}
				return (pos) => {
					if (pos + len > n) return fail(pos, desc), -1;
					for (let k = 0; k < len; k++) {
						if (cps[pos + k] !== lit[k]) return fail(pos, desc), -1;
					}
					return pos + len;
				};
			}
			case 'class': {
				const ascii = new Uint8Array(128);
				/** @type {Array<[number, number]>} */
				const wide = [];
				for (const [lo, hi] of e.ranges) {
					for (let c = lo; c <= Math.min(hi, 127); c++) ascii[c] = 1;
					if (hi > 127) wide.push([Math.max(lo, 128), hi]);
				}
				const negated = e.negated;
				const desc = e.source;
				return (pos) => {
					if (pos >= n) return fail(pos, desc), -1;
					const c = cps[pos];
					let hit = false;
					if (c < 128) hit = ascii[c] === 1;
					else for (const [lo, hi] of wide) if (c >= lo && c <= hi) { hit = true; break; }
					if (hit !== negated) return pos + 1;
					return fail(pos, desc), -1;
				};
			}
			case 'any':
				return (pos) => (pos < n ? pos + 1 : (fail(pos, 'any character'), -1));
			case 'seq': {
				const fns = e.items.map(compile);
				return (pos) => {
					const len = children.length;
					const savedEnv = env;
					let p = pos;
					for (let k = 0; k < fns.length; k++) {
						p = fns[k](p);
						if (p < 0) {
							children.length = len;
							env = savedEnv;
							return -1;
						}
					}
					return p;
				};
			}
			case 'capture': {
				const f = compile(e.expr);
				const name = e.name;
				return (pos) => {
					const r = f(pos);
					if (r < 0) return -1;
					env = { name, start: pos, end: r, text: null, next: env };
					return r;
				};
			}
			case 'backref': {
				const name = e.name;
				const desc = show(e);
				return (pos) => {
					const b = lookup(name);
					if (!b) return fail(pos, `${desc} (nothing captured)`), -1;
					const len = b.end - b.start;
					if (pos + len > n) return fail(pos, `${desc} ${JSON.stringify(bindingText(b))}`), -1;
					for (let k = 0; k < len; k++) {
						if (cps[pos + k] !== cps[b.start + k]) {
							return fail(pos, `${desc} ${JSON.stringify(bindingText(b))}`), -1;
						}
					}
					return pos + len;
				};
			}
			case 'choice': {
				const fns = e.alts.map(compile);
				return (pos) => {
					for (let k = 0; k < fns.length; k++) {
						const r = fns[k](pos);
						if (r >= 0) return r;
					}
					return -1;
				};
			}
			case 'opt': {
				const f = compile(e.expr);
				return (pos) => {
					const r = f(pos);
					return r >= 0 ? r : pos;
				};
			}
			case 'star':
			case 'plus': {
				const f = compile(e.expr);
				const plus = e.type === 'plus';
				return (pos) => {
					let p = pos;
					let count = 0;
					while (true) {
						const r = f(p);
						if (r < 0 || r === p) break; // r === p: nullable repetition (rejected by check.js)
						p = r;
						count++;
					}
					return plus && count === 0 ? -1 : p;
				};
			}
			case 'and':
			case 'not': {
				const f = compile(e.expr);
				const positive = e.type === 'and';
				const desc = (positive ? '&' : '!') + show(e.expr);
				return (pos) => {
					const len = children.length;
					const savedEnv = env;
					pred++;
					const r = f(pos);
					pred--;
					children.length = len;
					env = savedEnv; // captures inside a lookahead are discarded
					if (positive ? r >= 0 : r < 0) return pos;
					fail(pos, desc);
					return -1;
				};
			}
			case 'ref': {
				const id = ids.get(e.name);
				if (id === undefined) {
					const name = e.name;
					return () => {
						throw new Error(`undefined nonterminal ${name} (${e.loc.file}:${e.loc.line})`);
					};
				}
				return (pos) => ruleFns[id](pos);
			}
			case 'ext': {
				const ext = externals[e.name];
				const name = e.name;
				if (!ext) {
					return () => {
						throw new Error(`no implementation for external nonterminal @${name}`);
					};
				}
				const desc = '@' + name;
				if (ext.singleCodePoint) {
					return (pos) => {
						const r = pos < n ? ext.match(ctx, cpToU16[pos]) : -1;
						if (r < 0) return fail(pos, desc), -1;
						return u16ToCp[r];
					};
				}
				return (pos) => {
					const key = name + ':' + pos;
					let r = extMemo.get(key);
					if (r === undefined) {
						ctx.error = null;
						const u = ext.match(ctx, cpToU16[pos]);
						r = u < 0 ? -1 : u16ToCp[u];
						if (u >= 0 && r < 0) r = -1; // ended inside a surrogate pair
						extMemo.set(key, r);
						if (r < 0) extMemo.set(key + ':err', /** @type {any} */ (ctx.error));
					}
					if (r < 0) {
						const err = /** @type {any} */ (extMemo.get(key + ':err'));
						fail(pos, err ? `${desc} (${err})` : desc);
					}
					return r;
				};
			}
		}
	}

	for (const [name, p] of rules) {
		const id = /** @type {number} */ (ids.get(name));
		const body = compile(p.expr);
		const hidden = name.startsWith('_');
		const deps = [.../** @type {Set<string>} */ (backrefDeps.get(name))];
		/** @param {number} pos @returns {number | string} */
		const memoKey =
			deps.length === 0
				? (pos) => pos
				: (pos) => {
						let key = String(pos);
						for (const d of deps) {
							const b = lookup(d);
							key += b ? '\u0000=' + bindingText(b) : '\u0000-';
						}
						return key;
					};
		ruleFns[id] = (pos) => {
			let m = memo[id];
			if (!m) m = memo[id] = new Map();
			const key = memoKey(pos);
			const hit = m.get(key);
			if (hit !== undefined) {
				if (hit === null) return -1;
				if (!hidden) children.push(hit);
				return hit.end;
			}
			m.set(key, null); // guards against (rejected) left recursion
			const saved = children;
			const savedEnv = env;
			children = [];
			ruleStack.push(id);
			ruleStarts.push(pos);
			const end = body(pos);
			ruleStack.pop();
			ruleStarts.pop();
			env = savedEnv; // the invocation's captures end with it
			const kids = children;
			children = saved;
			if (end < 0) return -1;
			const node = { name, start: pos, end, children: kids };
			m.set(key, node);
			if (!hidden) children.push(node);
			return end;
		};
	}

	/**
	 * Parse `text` (already preprocessed) starting from nonterminal `start`.
	 * @param {string} text
	 * @param {string} start
	 * @param {{ ts?: boolean, lfOnly?: boolean, requireEnd?: boolean }} [opts]
	 * @returns {ParseResult}
	 */
	function parse(text, start, opts = {}) {
		const id = ids.get(start);
		if (id === undefined) throw new Error(`nonterminal ${start} is not defined`);

		const arr = [];
		cpToU16 = new Int32Array(text.length + 1);
		u16ToCp = new Int32Array(text.length + 1).fill(-1);
		let u = 0;
		while (u < text.length) {
			const c = /** @type {number} */ (text.codePointAt(u));
			cpToU16[arr.length] = u;
			u16ToCp[u] = arr.length;
			arr.push(c);
			u += c > 0xffff ? 2 : 1;
		}
		cpToU16[arr.length] = u;
		u16ToCp[u] = arr.length;
		cps = Int32Array.from(arr);
		n = cps.length;
		cpToU16 = cpToU16.slice(0, n + 1);

		memo = new Array(names.length);
		extMemo = new Map();
		env = null;
		children = [];
		maxFail = -1;
		expected = new Set();
		failRules = [];
		failStarts = [];
		pred = 0;
		ruleStack.length = 0;
		ruleStarts.length = 0;
		ctx = {
			source: text,
			ts: !!opts.ts,
			lfOnly: opts.lfOnly ?? !/\r(?!\n)|[\u2028\u2029]/.test(text),
			error: null
		};

		const end = ruleFns[id](0);
		const tree = end >= 0 ? (children.at(-1) ?? null) : null;
		const requireEnd = opts.requireEnd ?? true;
		if (end >= 0 && requireEnd && end < n) fail(end, 'end of input');
		const result = {
			ok: end >= 0 && (!requireEnd || end === n),
			end,
			tree,
			failure: { pos: maxFail, expected: [...expected], rules: failRules, starts: failStarts },
			length: n,
			cpToU16
		};
		// release memory held by the memo tables
		memo = [];
		extMemo = new Map();
		children = [];
		return result;
	}

	return { parse, rules, has: (/** @type {string} */ name) => rules.has(name) };
}

/**
 * @param {Expr} e
 * @param {(e: Expr) => void} visit
 */
function walk(e, visit) {
	visit(e);
	if (e.type === 'choice') e.alts.forEach((x) => walk(x, visit));
	else if (e.type === 'seq') e.items.forEach((x) => walk(x, visit));
	else if ('expr' in e) walk(e.expr, visit);
}

/** @param {number} c */
function lowerAscii(c) {
	return c >= 65 && c <= 90 ? c + 32 : c;
}
