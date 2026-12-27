/**
 * The ECMAScript syntax trees of the JavaScript fragments of a component, as input of the scope
 * analysis of the Lean model (formal/lean/SvelteStatic/EsScope.lean, `svelte-model check-es`),
 * and the pass of the differential test (tools/lean-check-diff.js) that compares the answers of
 * that analysis with those of tools/lean-check/convert.js and runs `check` on them.
 * See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-es).
 *
 * The trees are syntax only: each ESTree node of `svelte/compiler` `parse` (modern AST) is
 * written as a constructor of `SvelteStatic.Es.Es`, with TypeScript-only wrappers removed. No
 * scope, binding or reference is computed here; the Lean model computes them.
 *
 * `esGroups(source)` returns the groups of the analysis: the statements of each script, and
 * each template expression, pattern (a `{@const}` pattern as a `const` declarator, an each or
 * await pattern as a `let` declarator), snippet parameter list (the parameters of an arrow
 * function) and declaration tag.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync, execFileSync } from 'node:child_process';
import { parse, compile, compileModule } from 'svelte/compiler';
import { metaPlaceholderSource } from './convert.js';

const TS_WRAPPERS = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression']);
const SKIP_KEYS = new Set(['type', 'start', 'end', 'loc', 'range', '__parent', 'metadata', 'typeAnnotation', 'returnType', 'typeParameters', 'typeArguments', 'superTypeParameters', 'superTypeArguments', 'implements', 'decorators', 'leadingComments', 'trailingComments']);
const LEAVES = new Set(['ThisExpression', 'Super', 'MetaProperty', 'PrivateIdentifier', 'TemplateElement', 'EmptyStatement', 'DebuggerStatement', 'BreakStatement', 'ContinueStatement', 'ExportAllDeclaration']);
/** The node types of the template (not ESTree). */
const SVELTE = new Set(['Root', 'Fragment', 'Text', 'Comment', 'ExpressionTag', 'HtmlTag', 'ConstTag', 'DebugTag', 'RenderTag', 'AttachTag', 'DeclarationTag', 'IfBlock', 'EachBlock', 'AwaitBlock', 'KeyBlock', 'SnippetBlock', 'Attribute', 'SpreadAttribute', 'BindDirective', 'ClassDirective', 'StyleDirective', 'OnDirective', 'UseDirective', 'TransitionDirective', 'AnimateDirective', 'LetDirective', 'RegularElement', 'Component', 'SvelteElement', 'SvelteComponent', 'SvelteSelf', 'SvelteFragment', 'SvelteHead', 'SvelteBody', 'SvelteWindow', 'SvelteDocument', 'SvelteBoundary', 'SvelteOptions', 'SlotElement', 'TitleElement', 'Script', 'StyleSheet', 'Options']);

const isNode = (n) => n && typeof n === 'object' && typeof n.type === 'string';

/** UTF-16 offset -> code point offset. */
export function cpMap(source) {
	const cp = new Int32Array(source.length + 1);
	let k = 0;
	for (let i = 0; i < source.length; i++) {
		cp[i] = k;
		const c = source.charCodeAt(i);
		if (c >= 0xd800 && c <= 0xdbff && i + 1 < source.length) {
			cp[i + 1] = k;
			i++;
		}
		k++;
	}
	cp[source.length] = k;
	return cp;
}

/**
 * The JavaScript comments that precede the token at each position, with only white space and other
 * comments in between (as tools/lean-check/convert.js computes them for `JsStatic.ignores`).
 */
export function leadComments(source, comments) {
	const leadMap = new Map();
	const cs = [...(comments ?? [])].sort((x, y) => x.start - y.start);
	const byStart = new Map(cs.map((c) => [c.start, c]));
	for (const c of cs) {
		let pos = c.end;
		for (;;) {
			while (pos < source.length && /\s/.test(source[pos])) pos++;
			const nx = byStart.get(pos);
			if (nx) pos = nx.end;
			else break;
		}
		if (!leadMap.has(pos)) leadMap.set(pos, []);
		leadMap.get(pos).push(c.value);
	}
	return leadMap;
}

/**
 * The converter of ESTree nodes to `SvelteStatic.Es.Es` for one source text. With `leadMap`, the
 * comments that precede a class or a `new` expression, or an enclosing node of its root, are
 * recorded in `ignores` (`JsStatic.ignores` for the spans of the diagnostics of
 * SvelteStatic/EsCodes.lean, markup.ignore.script).
 */
export function esConverter(cp, leadMap = null, ignores = []) {
	const stack = [];
	const sp = (n) => ({ start: cp[n.start], stop: cp[n.end] });
	const ident = (id) => ({ name: id.name, span: sp(id) });
	const literal = (n) => {
		if (n.regex) return { regexp: { text: n.raw } };
		if (n.bigint !== undefined) return { bigint: { text: n.raw } };
		if (typeof n.value === 'string') return { string: { value: n.value } };
		if (typeof n.value === 'number') return { number: { text: n.raw } };
		if (typeof n.value === 'boolean') return { boolean: { value: n.value } };
		if (n.value === null) return 'null';
		return null;
	};
	// the String value of a literal (sec-state-field-declarations; `1n` has the name "1", `null` the
	// name "null", and a regular expression literal its source text), or null for another expression
	const litName = (k) => {
		if (k.type !== 'Literal') return null;
		if (k.regex && !k.value) return k.raw;
		if (k.bigint !== undefined) return String(BigInt(k.bigint));
		return String(k.value);
	};
	// the key of a class member or member access (sec-state-field-declarations)
	const key = (computed, k) => {
		// the types around a computed key are erased (ts.erase.static)
		while (computed && TS_WRAPPERS.has(k.type)) k = k.expression;
		if (computed) return litName(k) !== null ? { literal: { s: litName(k) } } : 'computed';
		if (k.type === 'PrivateIdentifier') return { privateName: { n: `#${k.name}` } };
		if (k.type === 'Identifier') return { name: { n: k.name } };
		if (k.type === 'Literal') return { literal: { s: litName(k) } };
		return 'computed';
	};
	const opt = (n) => (n ? [conv(n)] : []);
	const generic = (n) => {
		const kids = [];
		for (const k of Object.keys(n)) {
			if (SKIP_KEYS.has(k)) continue;
			const v = n[k];
			if (Array.isArray(v)) for (const c of v) isNode(c) && kids.push(conv(c));
			else if (isNode(v)) kids.push(conv(v));
		}
		return { node: { type: n.type, kids, sp: sp(n) } };
	};
	const fn = (n, kind) => ({
		func: {
			kind,
			name: n.id ? [ident(n.id)] : [],
			params: n.params.map(conv),
			body: n.body.type === 'BlockStatement' ? n.body.body.map(conv) : [conv(n.body)],
			exprBody: n.body.type !== 'BlockStatement',
			sp: sp(n)
		}
	});
	const member = (el) => {
		// a field with `declare`, an abstract member, an overload signature and an index signature are
		// erased (ts.erase.declarations)
		if (el.declare || el.abstract || el.type === 'TSAbstractMethodDefinition' || el.type === 'TSAbstractPropertyDefinition' || el.value?.type === 'TSDeclareMethod') return { leaf: { type: 'TSAmbientDeclaration', sp: sp(el) } };
		const k = el.key ? key(!!el.computed, el.key) : 'computed';
		const ke = el.computed && el.key ? [conv(el.key)] : [];
		switch (el.type) {
			case 'MethodDefinition':
				return { method: { kind: el.kind, static: !!el.static, key: k, keyExpr: ke, fn: conv(el.value), sp: sp(el) } };
			case 'PropertyDefinition':
			case 'AccessorProperty':
				return { field: { static: !!el.static, key: k, keyExpr: ke, value: opt(el.value), sp: sp(el) } };
			case 'StaticBlock':
				return { staticBlock: { body: el.body.map(conv), sp: sp(el) } };
			default:
				return { leaf: { type: el.type, sp: sp(el) } };
		}
	};
	const varKind = (k) => (k === 'var' ? 'var_' : k === 'let' ? 'let_' : 'const_');
	/** the top-level statement of the instance script that is converted */
	let reactive = null;
	function conv(n) {
		stack.push(n.start);
		try {
			if (leadMap && ['ClassDeclaration', 'ClassExpression', 'NewExpression'].includes(n.type)) {
				const cs = [];
				for (let i = stack.length - 1; i >= 0; i--) for (const v of leadMap.get(stack[i]) ?? []) if (!cs.includes(v)) cs.push(v);
				if (cs.length) ignores.push({ span: sp(n), comments: cs });
			}
			return conv0(n);
		} finally {
			stack.pop();
		}
	}
	function conv0(n) {
		if (TS_WRAPPERS.has(n.type)) return conv(n.expression);
		if (LEAVES.has(n.type)) return { leaf: { type: n.type, sp: sp(n) } };
		// an ambient declaration is erased and declares nothing (ts.erase.declarations)
		if (n.declare && /^(Variable|Class|Function)Declaration$/.test(n.type)) return { leaf: { type: 'TSAmbientDeclaration', sp: sp(n) } };
		switch (n.type) {
			case 'Identifier':
				return { ident: { name: n.name, sp: sp(n) } };
			case 'Literal': {
				const l = literal(n);
				return l ? { lit: { lit: l, sp: sp(n) } } : { leaf: { type: 'Literal', sp: sp(n) } };
			}
			case 'CallExpression':
				return { call: { callee: conv(n.callee), args: n.arguments.map(conv), optional: !!n.optional, sp: sp(n) } };
			case 'NewExpression':
				return { new: { callee: conv(n.callee), args: n.arguments.map(conv), sp: sp(n) } };
			case 'MemberExpression':
				return { member: { object: conv(n.object), property: n.computed ? [conv(n.property)] : [], key: key(!!n.computed, n.property), sp: sp(n) } };
			case 'AssignmentExpression':
				return { assign: { operator: n.operator, target: conv(n.left), value: conv(n.right), sp: sp(n) } };
			case 'UpdateExpression':
				return { update: { target: conv(n.argument), sp: sp(n) } };
			case 'AwaitExpression':
				return { await: { arg: conv(n.argument), sp: sp(n) } };
			case 'FunctionDeclaration':
				return fn(n, 'declaration');
			case 'FunctionExpression':
				return fn(n, 'expression');
			case 'ArrowFunctionExpression':
				return fn(n, 'arrow');
			case 'ClassDeclaration':
			case 'ClassExpression':
				return { cls: { decl: n.type === 'ClassDeclaration', name: n.id ? [ident(n.id)] : [], superClass: opt(n.superClass), members: n.body.body.map(member), sp: sp(n) } };
			case 'ObjectPattern':
				return { objectPat: { props: n.properties.map(conv), sp: sp(n) } };
			case 'ArrayPattern':
				return { arrayPat: { elems: n.elements.filter(Boolean).map(conv), sp: sp(n) } };
			case 'Property':
				return { property: { keyExpr: n.computed ? [conv(n.key)] : [], value: conv(n.value), sp: sp(n) } };
			case 'AssignmentPattern':
				return { defaultVal: { target: conv(n.left), value: conv(n.right), sp: sp(n) } };
			case 'RestElement':
			case 'SpreadElement':
				return { rest: { arg: conv(n.argument), sp: sp(n) } };
			case 'TSParameterProperty':
				return conv(n.parameter);
			case 'VariableDeclaration':
				return { varDecl: { kind: varKind(n.kind), decls: n.declarations.map((d) => ({ declarator: { target: conv(d.id), init: opt(d.init), sp: sp(d) } })), sp: sp(n) } };
			case 'BlockStatement':
				return { block: { body: n.body.map(conv), sp: sp(n) } };
			case 'ForStatement':
				return { forStmt: { head: [n.init, n.test, n.update].filter(Boolean).map(conv), body: conv(n.body), sp: sp(n) } };
			case 'ForInStatement':
			case 'ForOfStatement':
				return { forInOf: { isAwait: !!n.await, left: conv(n.left), right: conv(n.right), body: conv(n.body), sp: sp(n) } };
			case 'CatchClause':
				return { catchClause: { param: opt(n.param), body: n.body.body.map(conv), sp: sp(n) } };
			case 'SwitchStatement':
				return {
					switchStmt: {
						disc: conv(n.discriminant),
						cases: n.cases.map((c) => ({ node: { type: 'SwitchCase', kids: [...opt(c.test), ...c.consequent.map(conv)], sp: sp(c) } })),
						sp: sp(n)
					}
				};
			case 'LabeledStatement': {
				// only a statement of the instance script itself is a reactive statement: any other one is
				// put in a block, which declares nothing (`instanceStatement`)
				const labeled = { labeled: { dollar: n.label.name === '$', body: conv(n.body), sp: sp(n) } };
				return n.label.name === '$' && n !== reactive ? { block: { body: [labeled], sp: sp(n) } } : labeled;
			}
			case 'ImportDeclaration':
				return {
					importDecl: {
						source: String(n.source.value),
						specs: n.specifiers.map((s) => [ident(s.local), n.importKind === 'type' || s.importKind === 'type']),
						// the imported names written as identifiers (source.import.before-after-update)
						imported: n.specifiers.filter((s) => s.type === 'ImportSpecifier' && s.imported.type === 'Identifier').map((s) => s.imported.name),
						sp: sp(n)
					}
				};
			case 'ExportNamedDeclaration':
				if (n.declaration) return conv(n.declaration);
				if (!n.source && n.exportKind !== 'type') return { exportNamed: { locals: n.specifiers.filter((s) => s.local.type === 'Identifier').map((s) => conv(s.local)), sp: sp(n) } };
				return { leaf: { type: n.type, sp: sp(n) } };
			case 'ExportDefaultDeclaration':
				return conv(n.declaration);
			case 'TSEnumDeclaration':
				return { varDecl: { kind: 'const_', decls: [{ declarator: { target: conv(n.id), init: [], sp: sp(n) } }], sp: sp(n) } };
			default:
				if (n.type.startsWith('TS')) return { leaf: { type: n.type, sp: sp(n) } };
				return generic(n);
		}
	}
	/** `conv` of a root whose ancestors (for the comments) also start at the positions `starts`. */
	const convRoot = (n, starts = []) => {
		stack.push(...starts);
		try {
			return conv(n);
		} finally {
			stack.length -= starts.length;
		}
	};
	/**
	 * A top-level statement of the instance script. Labelled `$`, it is a reactive statement, and the
	 * analysis gives it a scope for its `var` declarations (`Es.Ctx.label`). Everywhere else, also in
	 * a module script and in a Svelte module, `$` is an ordinary label.
	 */
	const instanceStatement = (n) => {
		reactive = n;
		return conv(n);
	};
	return { conv, convRoot, instanceStatement, sp, ident };
}

/**
 * The groups of the scope analysis of a component (sec-annex-d-static-es): `{ roots, span, place }`
 * with `place` one of `module`, `instance` and `template`.
 */
export function esGroups(source, { metaPlaceholders = false, ignores = [] } = {}) {
	const ast = parse(metaPlaceholders ? metaPlaceholderSource(source) : source, { modern: true });
	const cp = cpMap(source);
	const { conv, convRoot, instanceStatement, sp } = esConverter(cp, leadComments(source, ast.comments), ignores);
	// the parentheses around a template expression are part of its fragment: a comment before them
	// precedes the fragment (markup.ignore.script)
	const parenStarts = (n) => {
		const out = [];
		let i = n.start - 1;
		for (;;) {
			while (i >= 0 && /\s/.test(source[i])) i--;
			if (i >= 0 && source[i] === '(') out.push(i--);
			else break;
		}
		return out;
	};
	const groups = [];
	for (const s of [ast.module, ast.instance]) {
		if (!s) continue;
		const program = s.content;
		const module = s.context === 'module' || s.attributes?.some((a) => a.name === 'module' || (a.name === 'context' && Array.isArray(a.value) && a.value.some((t) => t.data === 'module')));
		groups.push({ roots: program.body.map(module ? conv : instanceStatement), span: sp(program), place: module ? 'module' : 'instance' });
	}
	const decl = (kind, p) => ({ varDecl: { kind, decls: [{ declarator: { target: conv(p), init: [], sp: sp(p) } }], sp: sp(p) } });
	const expr = (e) => e && isNode(e) && groups.push({ roots: [convRoot(e, parenStarts(e))], span: sp(e), place: 'template' });
	const pat = (kind, p) => p && groups.push({ roots: [decl(kind, p)], span: sp(p), place: 'template' });
	const visit = (n) => {
		if (Array.isArray(n)) return n.forEach(visit);
		if (!isNode(n)) return;
		if (!SVELTE.has(n.type)) return expr(n);
		switch (n.type) {
			case 'ConstTag': {
				const d = n.declaration.declarations[0];
				pat('const_', d.id);
				expr(d.init);
				return;
			}
			case 'DeclarationTag':
				groups.push({ roots: [conv(n.declaration)], span: sp(n.declaration), place: 'template' });
				return;
			case 'DebugTag': {
				const ids = n.identifiers;
				if (ids.length === 1) expr(ids[0]);
				else if (ids.length > 1) {
					const span = { start: cp[ids[0].start], stop: cp[ids[ids.length - 1].end] };
					groups.push({ roots: [{ node: { type: 'SequenceExpression', kids: ids.map(conv), sp: span } }], span, place: 'template' });
				}
				return;
			}
			case 'EachBlock':
				expr(n.expression);
				pat('let_', n.context);
				expr(n.key);
				visit(n.body);
				visit(n.fallback);
				return;
			case 'AwaitBlock':
				expr(n.expression);
				pat('let_', n.value);
				pat('let_', n.error);
				visit(n.pending);
				visit(n.then);
				visit(n.catch);
				return;
			case 'SnippetBlock': {
				const ps = n.parameters;
				if (ps.length) {
					const span = { start: cp[ps[0].start], stop: cp[ps[ps.length - 1].end] };
					groups.push({ roots: [{ func: { kind: 'arrow', name: [], params: ps.map(conv), body: [], exprBody: false, sp: span } }], span, place: 'template' });
				}
				visit(n.body);
				return;
			}
			default:
				for (const k of Object.keys(n)) {
					if (k === 'metadata' || k === 'type' || k === 'start' || k === 'end' || k === 'name') continue;
					if (n.type === 'Root' && (k === 'module' || k === 'instance' || k === 'css' || k === 'options' || k === 'comments')) continue;
					visit(n[k]);
				}
		}
	};
	visit(ast.fragment);
	if (ast.options) visit(ast.options.attributes);
	return groups;
}

/** Whether the executable provides `check-es`. */
export function hasEs(exe) {
	try {
		return JSON.parse(execFileSync(exe, ['commands'], { encoding: 'utf8' })).some((c) => c.name === 'check-es' && c.implemented);
	} catch {
		return false;
	}
}

/** Runs one command of the executable on an array of inputs. */
export function runModel(exe, cmd, inputs, cwd) {
	const res = spawnSync(exe, [cmd], { cwd, input: JSON.stringify(inputs), maxBuffer: 1 << 30, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`${cmd}: ${res.stderr?.slice(0, 2000)} ${res.stdout?.slice(0, 2000)}`);
	return JSON.parse(res.stdout);
}

const key = (sp) => `${sp.start}:${sp.stop}`;
/** JSON with the keys of objects sorted. */
const canon = (v) => (Array.isArray(v) ? v.map(canon) : v && typeof v === 'object' ? Object.fromEntries(Object.keys(v).sort().map((k) => [k, canon(v[k])])) : v);
const sortJ = (xs) => xs.map((x) => JSON.stringify(canon(x))).sort();
const same = (a, b) => JSON.stringify(sortJ(a)) === JSON.stringify(sortJ(b));

/**
 * The first difference between the answers of the analysis (`check-es` output) and the answers
 * of convert.js for the covered fragments, or null.
 */
export function answersDiff(input, out, deviations = []) {
	const conv = new Map(input.syntax.fragments.map((e) => [`${e.kind}:${key(e.span)}`, e]));
	// the answers of the analysis with the conventions of convert.js (`syntaxConvert`): a
	// difference that disappears there is a documented deviation of convert.js from
	// sec-functiondepth step 5 (the expression body of an arrow function) or scope.arguments (the
	// parameters of a function), sec-annex-d-static-es-differential
	const alt = new Map((out.syntaxConvert ?? []).map((e) => [`${e.kind}:${key(e.span)}`, e]));
	for (const e of out.syntax) {
		const k = `${e.kind}:${key(e.span)}`;
		const c = conv.get(k);
		if (!c) continue;
		const a = alt.get(k);
		if (!same(e.declarations, c.declarations)) {
			if (a && same(a.declarations, c.declarations)) deviations.push(`declaration depth (arrow expression body) in ${k}: Lean ${JSON.stringify(e.declarations.filter((d) => !c.declarations.some((x) => JSON.stringify(canon(x)) === JSON.stringify(canon(d)))))}`);
			else return `declarations of ${e.kind} ${key(e.span)}: Lean ${JSON.stringify(e.declarations)} | convert ${JSON.stringify(c.declarations)}`;
		}
		if (!same(e.references, c.references)) {
			if (a && same(a.references, c.references)) deviations.push(`inNonArrowFunction (parameters) in ${k}: Lean ${JSON.stringify(e.references.filter((d) => !c.references.some((x) => JSON.stringify(canon(x)) === JSON.stringify(canon(d)))))}`);
			else return `references of ${e.kind} ${key(e.span)}: Lean ${JSON.stringify(e.references)} | convert ${JSON.stringify(c.references)}`;
		}
		if (e.topLevelAwait !== c.topLevelAwait) return `topLevelAwait of ${e.kind} ${key(e.span)}`;
	}
	// fragments of the Lean front end that convert.js answers only by re-keying (lean-check-diff.js
	// `rekey`): their static answers are not in convert.js's table, so they are not compared
	const frs = input.syntax.fragments;
	const rekeyed = new Set(
		frs
			.filter((e) => frs.some((f) => f !== e && f.kind === e.kind && f.span.start >= e.span.start && f.span.stop <= e.span.stop && (f.span.start > e.span.start || f.span.stop < e.span.stop) && JSON.stringify(canon([f.declarations, f.references])) === JSON.stringify(canon([e.declarations, e.references]))))
			.map((e) => `${e.kind}:${key(e.span)}`)
	);
	const keep = (xs) => xs.filter((x) => !rekeyed.has(`${x.kind}:${key(x.span)}`));
	const fragSet = (xs) => sortJ(keep(xs).map((x) => ({ k: x.kind, s: key(x.span), n: (x.names ?? x.labels ?? []).map((y) => (y.span ? `${y.name}@${key(y.span)}` : key(y))).sort() })));
	const S = input.static;
	const L = out.static;
	for (const f of ['classNames', 'assigns', 'labels', 'forAwaits']) if (JSON.stringify(fragSet(S[f] ?? [])) !== JSON.stringify(fragSet(L[f] ?? []))) return `${f}: Lean ${JSON.stringify(fragSet(L[f] ?? []))} | convert ${JSON.stringify(fragSet(S[f] ?? []))}`;
	if (JSON.stringify(sortJ((S.arrowAwaits ?? []).map((x) => key(x.span)))) !== JSON.stringify(sortJ((L.arrowAwaits ?? []).map((x) => key(x.span))))) return 'arrowAwaits';
	// the scopes of the declarations: the same partition within each fragment
	const cs = new Map((S.scopes ?? []).map((e) => [key(e.span), e.scope]));
	const ls = new Map((L.scopes ?? []).map((e) => [key(e.span), e.scope]));
	for (const e of out.syntax) {
		const ds = e.declarations.map((d) => key(d.span));
		for (const a of ds)
			for (const b of ds) if ((cs.get(a) === cs.get(b)) !== (ls.get(a) === ls.get(b))) return `scopes of ${a} and ${b} in ${e.kind} ${key(e.span)}`;
	}
	return null;
}

/**
 * The pass of the differential test: for every row with JavaScript facts, the analysis of the
 * ECMAScript syntax trees (`check-es`) must give the answers of convert.js for every covered
 * fragment, and `check` on those answers must give the diagnostics of `check` on the answers of
 * convert.js.
 */
export async function esPass(rows, checkOutputs, { exe, leanDir, verbose = false } = {}) {
	const items = [];
	const idx = [];
	const skipped = {};
	rows.forEach((r, i) => {
		if (!r.input || r.noFacts) return void (skipped['no JavaScript facts'] = (skipped['no JavaScript facts'] ?? 0) + 1);
		let groups;
		try {
			groups = esGroups(r.source, { metaPlaceholders: !!r.metaPlaceholders });
		} catch {
			try {
				groups = esGroups(r.source, { metaPlaceholders: true });
			} catch {
				return void (skipped['not parsed'] = (skipped['not parsed'] ?? 0) + 1);
			}
		}
		items.push({ ...r.input, es: groups.map(({ roots, span }) => ({ roots, span })) });
		idx.push(i);
	});
	const outs = items.length ? runModel(exe, 'check-es', items, leanDir) : [];
	const stats = {};
	const inc = (k) => (stats[k] = (stats[k] ?? 0) + 1);
	const disagreements = [];
	const deviations = [];
	let fragments = 0;
	outs.forEach((o, j) => {
		const r = rows[idx[j]];
		if (o.error) {
			inc('model input error');
			disagreements.push({ test: r.rel, why: 'model input error', detail: o.error });
			return;
		}
		fragments += o.covered;
		const devs = [];
		const d = answersDiff(items[j], o, devs);
		if (d) {
			inc('answers differ from convert.js');
			disagreements.push({ test: r.rel, why: 'answers', detail: d });
		} else if (devs.length) {
			inc('answers agree with convert.js up to its documented deviations');
			deviations.push({ test: r.rel, devs });
		} else inc('answers agree with convert.js');
		const base = checkOutputs[idx[j]];
		const norm = (x) => sortJ((x?.diagnostics ?? []).map((y) => `${y.code}@${key(y.span)}`));
		if (base && JSON.stringify(norm(base)) === JSON.stringify(norm(o))) inc('diagnostics of check agree');
		else if (devs.length) {
			inc('diagnostics of check differ by a documented deviation of convert.js');
			deviations.push({ test: r.rel, lean: norm(o), convert: norm(base), expected: r.expectedError ?? r.expectedWarnings });
		} else {
			inc('diagnostics of check differ');
			disagreements.push({ test: r.rel, why: 'diagnostics', lean: norm(o), convert: norm(base) });
		}
	});
	console.log(`scope analysis of JavaScript fragments (svelte-model check-es, sec-annex-d-static-es): ${items.length} tests, ${fragments} fragments covered`);
	for (const [k, v] of Object.entries(skipped).sort()) console.log(`  skipped, ${k}: ${v}`);
	for (const [k, v] of Object.entries(stats).sort()) console.log(`  ${k}: ${v}`);
	for (const d of deviations) console.log('  deviation of convert.js: ' + JSON.stringify(d).slice(0, 600));
	if (verbose) for (const d of disagreements) console.log('  ' + JSON.stringify(d).slice(0, 600));
	return { disagreements, stats, deviations };
}

/** The codes of `SvelteStatic.Es.ECode` (formal/lean/SvelteStatic/EsCodes.lean). */
export function extCodes(leanDir) {
	const src = fs.readFileSync(path.join(leanDir, 'SvelteStatic/EsCodes.lean'), 'utf8');
	const body = src.slice(src.indexOf('inductive ECode where'), src.indexOf('deriving', src.indexOf('inductive ECode where')));
	return new Set([...body.matchAll(/\|\s*([a-z][a-z0-9_]*)/g)].map((m) => m[1]));
}

/** The codes of `SvelteStatic.Code` (formal/lean/SvelteStatic/Diagnostic.lean). */
export function checkCodes(leanDir) {
	const src = fs.readFileSync(path.join(leanDir, 'SvelteStatic/Diagnostic.lean'), 'utf8');
	const body = src.slice(src.indexOf('inductive Code where'), src.indexOf('deriving', src.indexOf('inductive Code where')));
	return new Set([...body.matchAll(/\|\s*([a-z][a-z0-9_]*)/g)].map((m) => m[1]));
}

const PLACES = { module: 'moduleScript', instance: 'instanceScript', template: 'template' };

/** The input of `check-ext` for a row of the differential test. */
export function extInput(input, source) {
	let groups;
	let ignores = [];
	try {
		groups = esGroups(source, { ignores });
	} catch {
		ignores = [];
		groups = esGroups(source, { metaPlaceholders: true, ignores });
	}
	const have = new Set((input.static.ignores ?? []).map((e) => key(e.span)));
	const extra = ignores.filter((e) => !have.has(key(e.span)));
	return {
		...input,
		static: { ...input.static, ignores: [...(input.static.ignores ?? []), ...extra] },
		es: groups.map(({ roots, span, place }) => ({ roots, span, place: PLACES[place] }))
	};
}

/**
 * The comparison of the differential test (sec-annex-d-static-differential) restricted to the
 * codes `C`: a `compile-error` test with a decided code agrees when the model reports it among
 * its errors, with an undecided code when the model reports no error; the other tests when the
 * model reports no error and the multisets of decided warnings are equal.
 */
export function compareCodes(kind, expectedError, expectedWarnings, diagnostics, C) {
	const errs = diagnostics.filter((d) => d.severity === 'error').map((d) => d.code);
	const warns = diagnostics.filter((d) => d.severity === 'warning').map((d) => d.code).filter((c) => C.has(c));
	if (kind === 'compile-error') {
		if (C.has(expectedError)) return errs.includes(expectedError) ? null : `expected ${expectedError}, model ${JSON.stringify(errs)}`;
		return errs.length ? `expected ${expectedError} (undecided), model ${JSON.stringify(errs)}` : null;
	}
	if (errs.length) return `model rejects: ${JSON.stringify(errs)}`;
	if (kind === 'compile' && expectedWarnings === undefined) return null;
	const a = (expectedWarnings ?? []).filter((w) => C.has(w)).sort().join(',');
	const b = [...warns].sort().join(',');
	return a === b ? null : `warnings: expected [${a}], model [${b}]`;
}

/**
 * The diagnostics of a Svelte module without the warnings that the `warningFilter` compile option
 * filters out (options.compile.warning-filter): `check-module` and `check-module-runes` give the
 * warnings before the filter. A filter that throws filters nothing, as in tools/lean-check/unified-run.js.
 */
export function filterWarnings(diagnostics, co = {}) {
	if (typeof co.warningFilter !== 'function') return diagnostics;
	return diagnostics.filter((d) => {
		if (d.severity !== 'warning') return true;
		try {
			return !!co.warningFilter({ code: d.code, message: '', filename: 'main.svelte.js' });
		} catch {
			return true;
		}
	});
}

/**
 * The decided error codes that the model reports in a `compile-error` test besides the expected
 * one (the reference implementation stops at its first error, so an extra code is either a
 * second error of the source text or a spurious one; they are listed, not failed).
 */
export function extraErrors(kind, expectedError, diagnostics, C) {
	if (kind !== 'compile-error') return [];
	return [...new Set(diagnostics.filter((d) => d.severity === 'error' && C.has(d.code) && d.code !== expectedError).map((d) => d.code))];
}

/**
 * The warnings of the reference implementation among the codes `C`, for a test of kind `compile`
 * that lists no warnings (its expectation does not constrain them), or null when it rejects the
 * source text.
 */
export function referenceWarnings(source, { module = false, co = {} } = {}, C) {
	try {
		const r = module ? compileModule(source, { filename: 'main.svelte.js' }) : compile(source, { ...co, filename: 'main.svelte' });
		return r.warnings.map((w) => w.code).filter((c) => C.has(c)).sort();
	} catch {
		return null;
	}
}

/**
 * The pass of the differential test for `check-ext`: the rows of the main pass, compared over
 * the codes of `Code` and `ECode`.
 */
export async function extPass(rows, { exe, leanDir, verbose = false, skip = () => false } = {}) {
	const C = new Set([...checkCodes(leanDir), ...extCodes(leanDir)]);
	const E = extCodes(leanDir);
	const items = [];
	const idx = [];
	rows.forEach((r, i) => {
		if (!r.input || r.noFacts) return;
		try {
			items.push(extInput(r.input, r.source));
			idx.push(i);
		} catch {}
	});
	const outs = items.length ? runModel(exe, 'check-ext', items, leanDir) : [];
	const stats = {};
	const inc = (k) => (stats[k] = (stats[k] ?? 0) + 1);
	const disagreements = [];
	const notes = [];
	const perCode = {};
	outs.forEach((o, j) => {
		const r = rows[idx[j]];
		if (o.error) {
			inc('model input error');
			disagreements.push({ test: r.rel, why: o.error });
			return;
		}
		const d = compareCodes(r.kind, r.expectedError, r.expectedWarnings, o.diagnostics, C);
		if (d && skip(r.source)) {
			// another pass decides these components (codesPass)
			inc('differs, and check-ignores decides');
			notes.push({ test: r.rel, why: d });
			return;
		}
		const touches = [r.expectedError, ...(r.expectedWarnings ?? []), ...o.diagnostics.map((x) => x.code)].filter((c) => E.has(c));
		for (const c of new Set(touches)) (perCode[c] ??= { agree: 0, disagree: 0 })[d ? 'disagree' : 'agree']++;
		if (d) {
			inc('disagree');
			disagreements.push({ test: r.rel, why: d });
		} else inc('agree');
		const ex = extraErrors(r.kind, r.expectedError, o.diagnostics, E);
		if (ex.length) {
			inc('compile-error: model also reports other codes of ECode');
			notes.push({ test: r.rel, expected: r.expectedError, also: ex });
		}
		if (!d && r.kind === 'compile' && r.expectedWarnings === undefined) {
			const ref = referenceWarnings(r.source, { co: r.co }, E);
			const mine = o.diagnostics.filter((x) => x.severity === 'warning' && E.has(x.code)).map((x) => x.code).sort();
			if (ref === null) inc('compile (no warning list): reference rejects');
			else if (ref.join(',') === mine.join(',')) inc('compile (no warning list): warnings of ECode agree with the reference implementation');
			else {
				inc('compile (no warning list): warnings of ECode differ from the reference implementation');
				notes.push({ test: r.rel, reference: ref, model: mine });
			}
		}
	});
	console.log(`codes over ECMAScript syntax trees (svelte-model check-ext, sec-annex-d-static-es): ${items.length} tests`);
	for (const [k, v] of Object.entries(stats).sort()) console.log(`  ${k}: ${v}`);
	for (const [k, v] of Object.entries(perCode).sort()) console.log(`  ${k}: ${v.agree} agree, ${v.disagree} disagree`);
	for (const n of notes) console.log('  note: ' + JSON.stringify(n).slice(0, 600));
	if (verbose) for (const d of disagreements) console.log('  ' + JSON.stringify(d).slice(0, 600));
	return { disagreements, stats };
}

/** The input of `check-module` for the source text of a Svelte module (sec-svelte-modules-early-errors). */
export async function moduleInput(source) {
	const acorn = await import('acorn');
	const program = acorn.parse(source, { ecmaVersion: 'latest', sourceType: 'module' });
	const cp = cpMap(source);
	const { conv, sp, ident } = esConverter(cp);
	const bound = (p, out = []) => {
		if (!p) return out;
		if (p.type === 'Identifier') out.push(p);
		else if (p.type === 'ObjectPattern') p.properties.forEach((q) => bound(q.type === 'RestElement' ? q.argument : q.value, out));
		else if (p.type === 'ArrayPattern') p.elements.forEach((e) => bound(e, out));
		else if (p.type === 'RestElement') bound(p.argument, out);
		else if (p.type === 'AssignmentPattern') bound(p.left, out);
		return out;
	};
	const exports = [];
	for (const st of program.body) {
		if (st.type === 'ExportNamedDeclaration') {
			if (st.declaration?.type === 'VariableDeclaration') st.declaration.declarations.forEach((d) => bound(d.id).forEach((i) => exports.push(ident(i))));
			else if (st.declaration?.id) exports.push(ident(st.declaration.id));
			else if (!st.source) for (const s of st.specifiers) if (s.local.type === 'Identifier') exports.push({ name: s.local.name, span: sp(s) });
		} else if (st.type === 'ExportDefaultDeclaration' && st.declaration.type === 'Identifier') exports.push(ident(st.declaration));
	}
	return { roots: program.body.map(conv), span: sp(program), exports };
}

/**
 * The pass of the differential test for Svelte modules: every `compile-error`,
 * `compile-warning` and `compile` test whose only source file is `main.svelte.js`, compared over
 * the codes of `ECode` (sec-svelte-modules-early-errors); a source text that acorn rejects is left out (a
 * syntax error, `js_parse_error`). What `svelte-ignore` comments suppress is decided by module-warnings.js.
 */
export async function modulePass(suite, { exe, leanDir, verbose = false, filter } = {}) {
	const E = extCodes(leanDir);
	const rows = [];
	const walk = (d) => {
		let es = [];
		try {
			es = fs.readdirSync(d, { withFileTypes: true });
		} catch {
			return; // removed while walking (a temporary directory of another tool)
		}
		for (const e of es) {
			const p = path.join(d, e.name);
			if (e.isDirectory()) walk(p);
			else if (e.name === 'test.js') rows.push(path.dirname(p));
		}
	};
	walk(suite);
	const items = [];
	const meta = [];
	let rejected = 0;
	for (const dir of rows.sort()) {
		const rel = path.relative(suite, dir);
		if (filter && !rel.includes(filter)) continue;
		if (!fs.existsSync(path.join(dir, 'test.js'))) continue;
		const src = fs.readFileSync(path.join(dir, 'test.js'), 'utf8');
		const kind = /kind:\s*['"](compile-error|compile-warning|compile)['"]/.exec(src)?.[1];
		if (!kind) continue;
		const files = fs.readdirSync(dir).filter((f) => f !== 'test.js');
		if (files.length !== 1 || files[0] !== 'main.svelte.js') continue;
		const t = (await import(path.join(dir, 'test.js'))).default;
		try {
			items.push(await moduleInput(fs.readFileSync(path.join(dir, 'main.svelte.js'), 'utf8')));
			meta.push({ rel, kind, expectedError: t.error?.code, expectedWarnings: t.warnings, co: t.compileOptions, source: fs.readFileSync(path.join(dir, 'main.svelte.js'), 'utf8') });
		} catch {
			rejected++;
		}
	}
	const outs = items.length ? runModel(exe, 'check-module', items, leanDir) : [];
	const { decideModuleWarnings } = await import('./module-warnings.js');
	await decideModuleWarnings(outs.map((out, j) => ({ source: meta[j].source, out })));
	const stats = {};
	const inc = (k) => (stats[k] = (stats[k] ?? 0) + 1);
	const disagreements = [];
	const notes = [];
	const perCode = {};
	outs.forEach((o, j) => {
		const r = meta[j];
		o.diagnostics = filterWarnings(o.diagnostics ?? [], r.co);
		const d = compareCodes(r.kind, r.expectedError, r.expectedWarnings, o.diagnostics, E);
		const touches = [r.expectedError, ...(r.expectedWarnings ?? []), ...(o.diagnostics ?? []).map((x) => x.code)].filter((c) => E.has(c));
		for (const c of new Set(touches)) (perCode[c] ??= { agree: 0, disagree: 0 })[d ? 'disagree' : 'agree']++;
		if (d) {
			inc(`${r.kind}: disagree`);
			disagreements.push({ test: r.rel, why: d });
		} else inc(`${r.kind}: agree`);
		const ex = extraErrors(r.kind, r.expectedError, o.diagnostics ?? [], E);
		if (ex.length) {
			inc('compile-error: model also reports other codes of ECode');
			notes.push({ test: r.rel, expected: r.expectedError, also: ex });
		}
		if (!d && r.kind === 'compile' && r.expectedWarnings === undefined) {
			const ref = referenceWarnings(r.source, { module: true }, E);
			const mine = (o.diagnostics ?? []).filter((x) => x.severity === 'warning').map((x) => x.code).sort();
			if (ref === null) inc('compile (no warning list): reference rejects');
			else if (ref.join(',') === mine.join(',')) inc('compile (no warning list): warnings agree with the reference implementation');
			else {
				inc('compile (no warning list): warnings differ from the reference implementation');
				notes.push({ test: r.rel, reference: ref, model: mine });
			}
		}
	});
	console.log(`Svelte modules (svelte-model check-module, sec-annex-d-static-es): ${items.length} tests (${rejected} rejected by acorn and left out)`);
	for (const [k, v] of Object.entries(stats).sort()) console.log(`  ${k}: ${v}`);
	for (const [k, v] of Object.entries(perCode).sort()) console.log(`  ${k}: ${v.agree} agree, ${v.disagree} disagree`);
	for (const n of notes) console.log('  note: ' + JSON.stringify(n).slice(0, 600));
	if (verbose) for (const d of disagreements) console.log('  ' + JSON.stringify(d).slice(0, 600));
	return { disagreements, stats };
}
