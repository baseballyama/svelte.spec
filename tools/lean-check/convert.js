/**
 * Converts a component to the input of `svelte-model check` (formal/lean/SvelteStatic):
 *
 *   { component: SvelteCore.Component, syntax: SvelteCore.SyntaxTable,
 *     static: SvelteStatic.StaticTable, options: SvelteStatic.CheckOptions }
 *
 * The abstract syntax is built from the AST of the reference parser (`svelte/compiler` `parse`,
 * modern AST), because the Lean parser (SvelteSyntax) does not provide `parse` yet. The answers
 * of the syntax oracles (JsSyntax, JsStatic) are computed here from the ESTree nodes of that AST
 * by a small ECMAScript scope analysis. Positions are converted from UTF-16 offsets to code
 * points. See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-executable).
 */
import { parse } from 'svelte/compiler';

/** Thrown for a construct the converter does not support (the test is then outside the subset). */
export class Unsupported extends Error {}

const TS_WRAPPERS = new Set([
	'TSAsExpression',
	'TSSatisfiesExpression',
	'TSNonNullExpression',
	'TSTypeAssertion',
	'TSInstantiationExpression'
]);
const SKIP_KEYS = new Set([
	'type',
	'start',
	'end',
	'loc',
	'range',
	'__parent',
	'metadata',
	'typeAnnotation',
	'returnType',
	'typeParameters',
	'typeArguments',
	'superTypeParameters',
	'superTypeArguments',
	'implements',
	'decorators',
	'leadingComments',
	'trailingComments'
]);
const FUNCTIONS = new Set(['FunctionDeclaration', 'FunctionExpression', 'ArrowFunctionExpression']);

/** @param {any} n */
const isNode = (n) => n && typeof n === 'object' && typeof n.type === 'string';

/** Sets `__parent` on every node below `node`. */
function link(node, parent) {
	if (!isNode(node)) return;
	Object.defineProperty(node, '__parent', { value: parent, enumerable: false, configurable: true, writable: true });
	for (const key of Object.keys(node)) {
		if (key === '__parent' || key === 'metadata') continue;
		const v = node[key];
		if (Array.isArray(v)) for (const c of v) link(c, node);
		else if (isNode(v)) link(v, node);
	}
}

/** BoundNames of a pattern (ECMA-262), as identifier nodes. */
export function boundIds(p, out = []) {
	if (!p) return out;
	switch (p.type) {
		case 'Identifier':
			out.push(p);
			break;
		case 'ObjectPattern':
			for (const prop of p.properties) boundIds(prop.type === 'RestElement' ? prop.argument : prop.value, out);
			break;
		case 'ArrayPattern':
			for (const e of p.elements) boundIds(e, out);
			break;
		case 'RestElement':
			boundIds(p.argument, out);
			break;
		case 'AssignmentPattern':
			boundIds(p.left, out);
			break;
		case 'TSParameterProperty':
			boundIds(p.parameter, out);
			break;
		case 'VariableDeclaration':
			for (const d of p.declarations) boundIds(d.id, out);
			break;
	}
	return out;
}

/**
 * Scope analysis of a set of root nodes (one "top fragment"): declarations, references (with
 * their role and enclosing function bodies) and await expressions. With `instance`, the roots are
 * the statements of the instance script: a statement labelled `$` among them is a reactive
 * statement, whose scope receives its `var` declarations (sec-scope-tree item 4).
 */
function analyze(roots, { instance = false } = {}) {
	const ROOT = { parent: null, start: -1, end: Infinity, names: new Map(), fn: true };
	const decls = [];
	const refs = [];
	const awaits = [];
	const labels = [];
	const classes = [];
	const arrowAwaits = [];
	// whether the node is in an argument of a `$derived` call, with no function body in between: such
	// an argument is the root of the awaits in it (sec-issuspendingawait step 2.b, bind.early.await)
	let derivedArg = false;

	const mkScope = (parent, node, fn = false) => ({ parent, start: node.start, end: node.end, names: new Map(), fn });
	// `fns`: the enclosing function bodies and class static blocks, and the parameter lists (`params`)
	// of functions, which do not count for FunctionDepth (sec-functiondepth step 5) but are inside the
	// function for scope.arguments
	const fnScope = (s) => {
		while (!s.fn) s = s.parent;
		return s;
	};
	const declare = (id, form, scope, fns) => {
		const d = { name: id.name, start: id.start, end: id.end, form, scope, fns, node: id, param: form === 'parameter' };
		decls.push(d);
		if (!scope.names.has(id.name)) scope.names.set(id.name, d);
	};
	// `head`: an identifier of the left-hand side of a for-in or for-of statement (an assignment
	// target that is not that of an assignment expression); `updateRoot`: the root identifier of a
	// member expression that is the operand of an update expression
	const ref = (id, role, scope, fns, flags = {}) =>
		refs.push({ name: id.name, start: id.start, end: id.end, role, scope, fns, node: id, head: !!flags.head, updateRoot: !!flags.updateRoot });

	function declPattern(p, form, scope, fns) {
		if (!p) return;
		switch (p.type) {
			case 'Identifier':
				declare(p, form, scope, fns);
				break;
			case 'ObjectPattern':
				for (const prop of p.properties) {
					if (prop.type === 'RestElement') declPattern(prop.argument, form, scope, fns);
					else {
						if (prop.computed) expr(prop.key, scope, fns);
						declPattern(prop.value, form, scope, fns);
					}
				}
				break;
			case 'ArrayPattern':
				for (const e of p.elements) declPattern(e, form, scope, fns);
				break;
			case 'RestElement':
				declPattern(p.argument, form, scope, fns);
				break;
			case 'AssignmentPattern':
				declPattern(p.left, form, scope, fns);
				expr(p.right, scope, fns);
				break;
			case 'TSParameterProperty':
				declPattern(p.parameter, form, scope, fns);
				break;
		}
	}

	function assignTarget(p, role, scope, fns, head = false) {
		if (!p) return;
		if (TS_WRAPPERS.has(p.type)) return assignTarget(p.expression, role, scope, fns, head);
		switch (p.type) {
			case 'Identifier':
				ref(p, role, scope, fns, { head });
				break;
			case 'MemberExpression':
				member(p, scope, fns, true);
				break;
			case 'ObjectPattern':
			case 'ObjectExpression':
				for (const prop of p.properties) {
					if (prop.type === 'RestElement' || prop.type === 'SpreadElement') assignTarget(prop.argument, role, scope, fns, head);
					else {
						if (prop.computed) expr(prop.key, scope, fns);
						assignTarget(prop.value, role, scope, fns, head);
					}
				}
				break;
			case 'ArrayPattern':
			case 'ArrayExpression':
				for (const e of p.elements) assignTarget(e, role, scope, fns, head);
				break;
			case 'RestElement':
			case 'SpreadElement':
				assignTarget(p.argument, role, scope, fns, head);
				break;
			case 'AssignmentPattern':
				assignTarget(p.left, role, scope, fns, head);
				expr(p.right, scope, fns);
				break;
			default:
				expr(p, scope, fns);
		}
	}

	function member(m, scope, fns, mutate, updateRoot = false) {
		let o = m;
		const parts = [];
		while (o.type === 'MemberExpression' || TS_WRAPPERS.has(o.type)) {
			if (o.type === 'MemberExpression') {
				if (o.computed) parts.push(o.property);
				o = o.object;
			} else o = o.expression;
		}
		if (o.type === 'Identifier') ref(o, mutate ? 'mutate' : 'read', scope, fns, { updateRoot });
		else expr(o, scope, fns);
		for (const p of parts) expr(p, scope, fns);
	}

	function fn(node, scope, fns) {
		let s = scope;
		if (node.type === 'FunctionExpression' && node.id) {
			s = mkScope(scope, node);
			declare(node.id, 'functionName', s, fns);
		}
		const inner = mkScope(s, node, true);
		const arrow = node.type === 'ArrowFunctionExpression';
		const inParams = [...fns, { start: node.start, end: node.end, node, arrow, params: true }];
		for (const p of node.params) declPattern(p, 'parameter', inner, inParams);
		const body = node.body;
		const fns2 = [...fns, { start: body.start, end: body.end, node, arrow, exprBody: body.type !== 'BlockStatement' }];
		const outerArg = derivedArg;
		derivedArg = false;
		if (body.type === 'BlockStatement') for (const st of body.body) stmt(st, inner, fns2);
		else expr(body, inner, fns2);
		derivedArg = outerArg;
	}

	function cls(node, scope, fns) {
		let s = scope;
		if (node.type === 'ClassExpression' && node.id) {
			classes.push({ name: node.id.name, start: node.id.start, end: node.id.end, scope, fns });
			s = mkScope(scope, node);
			declare(node.id, 'className', s, fns);
		}
		if (node.superClass) expr(node.superClass, s, fns);
		for (const el of node.body.body) {
			// abstract methods and overload signatures have no body and are erased (ts.erase.declarations)
			if (el.type === 'MethodDefinition' && !el.value?.body) continue;
			if (el.computed) expr(el.key, s, fns);
			if (el.type === 'MethodDefinition') fn(el.value, s, fns);
			else if (el.type === 'PropertyDefinition' || el.type === 'AccessorProperty') {
				if (el.value) expr(el.value, s, fns);
			} else if (el.type === 'StaticBlock') {
				const inner = mkScope(s, el, true);
				const fns2 = [...fns, { start: el.start, end: el.end, node: el, arrow: false, staticBlock: true }];
				const outerArg = derivedArg;
				derivedArg = false;
				for (const st of el.body) stmt(st, inner, fns2);
				derivedArg = outerArg;
			}
		}
	}

	function stmt(node, scope, fns) {
		if (!isNode(node)) return;
		// an ambient declaration is erased and declares nothing (ts.erase.declarations)
		if (node.declare && /^(Variable|Class|Function)Declaration$/.test(node.type)) return;
		switch (node.type) {
			case 'VariableDeclaration': {
				const target = node.kind === 'var' ? fnScope(scope) : scope;
				const form = node.kind === 'var' ? 'var_' : node.kind === 'let' ? 'let_' : 'const_';
				for (const d of node.declarations) {
					declPattern(d.id, form, target, fns);
					if (d.init) expr(d.init, scope, fns);
				}
				return;
			}
			case 'FunctionDeclaration':
				if (node.id) declare(node.id, 'function_', scope, fns);
				return fn(node, scope, fns);
			case 'ClassDeclaration':
				if (node.id) declare(node.id, 'class_', scope, fns);
				return cls(node, scope, fns);
			case 'ImportDeclaration':
				for (const s of node.specifiers)
					declare(s.local, node.importKind === 'type' || s.importKind === 'type' ? 'typeImport' : 'import_', scope, fns);
				return;
			case 'ExportNamedDeclaration':
				if (node.declaration) return stmt(node.declaration, scope, fns);
				if (!node.source && node.exportKind !== 'type')
					for (const s of node.specifiers) if (s.local.type === 'Identifier') ref(s.local, 'read', scope, fns);
				return;
			case 'ExportDefaultDeclaration': {
				const d = node.declaration;
				if (d.type === 'FunctionDeclaration' || d.type === 'ClassDeclaration') return stmt(d, scope, fns);
				return expr(d, scope, fns);
			}
			case 'ExportAllDeclaration':
				return;
			case 'BlockStatement': {
				const s = mkScope(scope, node);
				for (const st of node.body) stmt(st, s, fns);
				return;
			}
			case 'ForStatement':
			case 'ForInStatement':
			case 'ForOfStatement': {
				const s = mkScope(scope, node);
				if (node.type === 'ForOfStatement' && node.await) awaits.push({ start: node.start, end: node.end, fns, forAwait: true });
				if (node.type === 'ForStatement') {
					if (node.init) node.init.type === 'VariableDeclaration' ? stmt(node.init, s, fns) : expr(node.init, s, fns);
					if (node.test) expr(node.test, s, fns);
					if (node.update) expr(node.update, s, fns);
				} else {
					if (node.left.type === 'VariableDeclaration') stmt(node.left, s, fns);
					else assignTarget(node.left, 'assign', s, fns, true);
					expr(node.right, s, fns);
				}
				return stmt(node.body, s, fns);
			}
			case 'TryStatement':
				stmt(node.block, scope, fns);
				if (node.handler) {
					const s = mkScope(scope, node.handler);
					if (node.handler.param) declPattern(node.handler.param, 'catchParameter', s, fns);
					for (const st of node.handler.body.body) stmt(st, s, fns);
				}
				if (node.finalizer) stmt(node.finalizer, scope, fns);
				return;
			case 'SwitchStatement': {
				expr(node.discriminant, scope, fns);
				const s = mkScope(scope, node);
				for (const c of node.cases) {
					if (c.test) expr(c.test, s, fns);
					for (const st of c.consequent) stmt(st, s, fns);
				}
				return;
			}
			case 'LabeledStatement':
				if (node.label.name === '$') labels.push({ start: node.start, end: node.end, node });
				return stmt(node.body, instance && node.label.name === '$' && scope === ROOT ? mkScope(scope, node, true) : scope, fns);
			case 'BreakStatement':
			case 'ContinueStatement':
			case 'EmptyStatement':
			case 'DebuggerStatement':
				return;
			case 'ExpressionStatement':
				return expr(node.expression, scope, fns);
			case 'IfStatement':
				expr(node.test, scope, fns);
				stmt(node.consequent, scope, fns);
				return stmt(node.alternate, scope, fns);
			case 'WhileStatement':
			case 'DoWhileStatement':
				expr(node.test, scope, fns);
				return stmt(node.body, scope, fns);
			case 'ReturnStatement':
			case 'ThrowStatement':
				return expr(node.argument, scope, fns);
			case 'TSEnumDeclaration':
				return declare(node.id, 'const_', scope, fns);
			default:
				if (node.type.startsWith('TS')) return;
				return expr(node, scope, fns);
		}
	}

	function expr(node, scope, fns) {
		if (!isNode(node)) return;
		if (TS_WRAPPERS.has(node.type)) return expr(node.expression, scope, fns);
		switch (node.type) {
			case 'Identifier':
				return ref(node, 'read', scope, fns);
			case 'MemberExpression':
				return member(node, scope, fns, false);
			case 'FunctionExpression':
			case 'ArrowFunctionExpression':
				return fn(node, scope, fns);
			case 'ClassExpression':
				return cls(node, scope, fns);
			case 'AssignmentExpression':
				if (node.operator === '=') assignTarget(node.left, 'assign', scope, fns);
				else {
					let l = node.left;
					while (TS_WRAPPERS.has(l.type)) l = l.expression;
					if (l.type === 'Identifier') ref(l, 'update', scope, fns);
					else if (l.type === 'MemberExpression') member(l, scope, fns, true);
					else expr(l, scope, fns);
				}
				return expr(node.right, scope, fns);
			case 'UpdateExpression': {
				let a = node.argument;
				while (TS_WRAPPERS.has(a.type)) a = a.expression;
				if (a.type === 'Identifier') return ref(a, 'update', scope, fns);
				if (a.type === 'MemberExpression') return member(a, scope, fns, true, true);
				return expr(a, scope, fns);
			}
			case 'AwaitExpression':
				awaits.push({ start: node.start, end: node.end, fns });
				{
					const bodies = fns.filter((f) => !f.params);
					if (!derivedArg && bodies.length && bodies[bodies.length - 1].arrow) arrowAwaits.push(bodies[bodies.length - 1].node);
				}
				return expr(node.argument, scope, fns);
			case 'CallExpression': {
				expr(node.callee, scope, fns);
				const outerArg = derivedArg;
				if (node.callee.type === 'Identifier' && node.callee.name === '$derived') derivedArg = true;
				for (const a of node.arguments) expr(a, scope, fns);
				derivedArg = outerArg;
				return;
			}
			case 'Property':
				if (node.computed) expr(node.key, scope, fns);
				if (node.value && FUNCTIONS.has(node.value.type) && (node.kind !== 'init' || node.method)) return fn(node.value, scope, fns);
				return expr(node.value, scope, fns);
			case 'MetaProperty':
			case 'ThisExpression':
			case 'Super':
			case 'Literal':
			case 'PrivateIdentifier':
			case 'TemplateElement':
				return;
			case 'VariableDeclaration':
			case 'BlockStatement':
				return stmt(node, scope, fns);
			case 'ObjectPattern':
			case 'ArrayPattern':
				return assignTarget(node, 'assign', scope, fns);
			default:
				if (node.type.startsWith('TS')) return;
				for (const key of Object.keys(node)) {
					if (SKIP_KEYS.has(key)) continue;
					const v = node[key];
					if (Array.isArray(v)) for (const c of v) expr(c, scope, fns);
					else if (isNode(v)) expr(v, scope, fns);
				}
		}
	}

	for (const r of roots) stmt(r, ROOT, []);
	for (const r of [...refs, ...classes]) {
		let s = r.scope;
		r.decl = null;
		while (s) {
			if (s.names.has(r.name)) {
				r.decl = s.names.get(r.name);
				break;
			}
			s = s.parent;
		}
	}
	return { decls, refs, awaits, labels, classes, arrowAwaits };
}

/** The Unicode properties ID_Start and ID_Continue of the code points of `text` outside ASCII
 * (`JsStatic.idStart`, `JsStatic.idContinue`). */
export function unicodeEntries(text) {
	const seen = new Set();
	const out = [];
	for (const ch of text) {
		const c = ch.codePointAt(0);
		if (c < 128 || seen.has(c)) continue;
		seen.add(c);
		out.push({ code: c, idStart: /\p{ID_Start}/u.test(ch), idContinue: /\p{ID_Continue}/u.test(ch) });
	}
	return out;
}

/** The special elements whose placement, number and content the reference parser checks. */
const META = ['window', 'document', 'body', 'head', 'options'];

/**
 * The source text with every `svelte:window`, `svelte:document`, `svelte:body`, `svelte:head` and
 * `svelte:options` tag name written with `-` instead of `:` (same length, so positions do not
 * change). The reference parser rejects a component whose such elements are misplaced, repeated or
 * (for `svelte:options`) not empty, with `svelte_meta_invalid_placement`, `svelte_meta_duplicate`
 * or `svelte_meta_invalid_content`, before there is an AST; with the placeholder names it parses
 * them as regular elements, and `convert` turns them back into the special elements, so that the
 * model decides these codes. Used only when the original source is rejected by the reference
 * parser (`metaPlaceholders`).
 */
export function metaPlaceholderSource(source) {
	return source.replace(new RegExp(`(</?)svelte:(${META.join('|')})(?=[\\s/>])`, 'g'), '$1svelte-$2');
}

/**
 * Converts a component source to the JSON input of `svelte-model check`. With
 * `{ metaPlaceholders: true }` the source is parsed as `metaPlaceholderSource(source)` and the
 * placeholder elements are converted to the special elements they stand for.
 */
export function convert(source, options = {}, { metaPlaceholders = false } = {}) {
	const ast = parse(metaPlaceholders ? metaPlaceholderSource(source) : source, { modern: true });
	const placeholder = (n) =>
		metaPlaceholders && n.type === 'RegularElement' && META.some((m) => n.name === `svelte-${m}`) ? n.name.slice(7) : null;
	// UTF-16 offset -> code point offset
	const cp = new Int32Array(source.length + 1);
	{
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
	}
	const span = (a, b) => ({ start: cp[a], stop: cp[b] });
	const js = (kind, a, b) => ({ kind, span: span(a, b), text: source.slice(a, b) });

	const fragments = new Map(); // key -> FragmentEntry
	const bound = [];
	const sites = new Map();
	const labelsOut = [];
	const ignoresOut = new Map();
	const classOut = [];
	const scopesOut = new Map();
	const arrowOut = new Map();
	const forAwaitOut = [];
	const assignsOut = [];
	const localConstOut = new Map();
	const forHeadsOut = new Map();
	const scopeIds = new Map();
	const scopeId = (sc, param) => {
		const k = sc;
		if (!scopeIds.has(k)) scopeIds.set(k, scopeIds.size * 2 + 1);
		return scopeIds.get(k) + (param ? 1 : 0);
	};

	// JavaScript comments (ast.comments): the comments that precede the token at each position, with
	// only white space and other comments in between (`JsStatic.ignores`)
	const leadMap = new Map();
	{
		const cs = [...(ast.comments ?? [])].sort((x, y) => x.start - y.start);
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
	}
	/** The comments that precede `node` or an enclosing node of its fragment. */
	function ignoresOf(node) {
		const out = [];
		for (let n = node; n; n = n.__parent) for (const v of leadMap.get(n.start) ?? []) if (!out.includes(v)) out.push(v);
		return out;
	}
	function recordIgnores(node) {
		const cs = ignoresOf(node);
		if (cs.length) ignoresOut.set(`${cp[node.start]}:${cp[node.end]}`, { span: span(node.start, node.end), comments: cs });
	}

	/** Registers the facts of the fragment [a, b) of an analysis. */
	function register(A, kind, a, b, shapeNode, extra = {}) {
		const j = js(kind, a, b);
		const key = `${kind}:${j.span.start}:${j.span.stop}`;
		if (fragments.has(key)) return j;
		const within = (x) => a <= x.start && x.end <= b;
		const entry = {
			kind,
			span: j.span,
			shape: { other: null },
			declarations: A.decls.filter(within).map((d) => ({
				name: d.name,
				span: span(d.start, d.end),
				form: d.form,
				// an arrow function whose body is an expression does not count (sec-functiondepth step 5)
				depth: d.fns.filter((f) => !f.params && !f.exprBody && a <= f.node.start && f.node.end <= b).length
			})),
			references: A.refs
				.filter((r) => within(r) && (r.decl === null || !(a <= r.decl.scope.start && r.decl.scope.end <= b)))
				.map((r) => {
					const fs = r.fns.filter((f) => a <= f.node.start && f.node.end <= b);
					return {
						name: r.name,
						span: span(r.start, r.end),
						role: r.role,
						depth: fs.filter((f) => !f.params).length,
						inNonArrowFunction: fs.some((f) => !f.arrow && !f.staticBlock)
					};
				}),
			topLevelAwait: A.awaits.some((w) => !w.forAwait && within(w) && !w.fns.some((f) => !f.params && a <= f.node.start && f.node.end <= b)),
			topLevel: extra.topLevel ?? []
		};
		fragments.set(key, entry);
		for (const d of A.decls.filter(within)) scopesOut.set(`${cp[d.start]}:${cp[d.end]}`, { span: span(d.start, d.end), scope: scopeId(d.scope, d.param) });
		if (A.awaits.some((w) => w.forAwait && within(w) && !w.fns.some((f) => !f.params && a <= f.node.start && f.node.end <= b)))
			forAwaitOut.push({ kind, span: j.span });
		const cn = (A.classes ?? []).filter((k) => within(k) && (k.decl === null || !(a <= k.decl.scope.start && k.decl.scope.end <= b)));
		if (cn.length) classOut.push({ kind, span: j.span, names: cn.map((k) => ({ name: k.name, span: span(k.start, k.end) })) });
		for (const n of A.arrowAwaits ?? []) arrowOut.set(`${cp[n.start]}:${cp[n.end]}`, { kind: 'expression', span: span(n.start, n.end) });
		// the targets of the assignment expressions and update expressions of the fragment, at any
		// depth, whether or not they resolve inside it (`JsStatic.assignTargets`)
		const tgts = A.refs.filter(
			(r) => within(r) && (r.role === 'update' || (r.role === 'assign' && !r.head) || (r.role === 'mutate' && r.updateRoot))
		);
		// those whose name resolves inside the fragment to a constant of a nested scope
		// (formal/lean/SvelteStatic/LocalConst.lean)
		for (const r of A.refs)
			if (within(r) && (r.role === 'update' || (r.role === 'assign' && !r.head)) && r.decl?.form === 'const_' && r.decl.scope.start !== -1)
				localConstOut.set(`${r.start}:${r.end}`, span(r.start, r.end));
		// the identifiers that the head of a `for`-`in` or `for`-`of` statement assigns, which is no
		// assignment expression (legacy.reactive.module-dependency)
		for (const r of A.refs) if (within(r) && r.head && r.role === 'assign') forHeadsOut.set(`${r.start}:${r.end}`, span(r.start, r.end));
		if (tgts.length) assignsOut.push({ kind, span: j.span, names: tgts.map((r) => ({ name: r.name, span: span(r.start, r.end) })) });
		const ls = (A.labels ?? []).filter((l) => within(l) && !(l.start === a && l.end === b));
		if (ls.length) labelsOut.push({ kind, span: j.span, labels: ls.map((l) => span(l.start, l.end)) });
		entry.shape = 'other';
		if (shapeNode) entry.shape = shapeOf(A, shapeNode, 3);
		return j;
	}

	const sub = (A, n, depth) => {
		if (!n) return null;
		return depth > 0 ? registerNode(A, n, depth - 1) : js('expression', n.start, n.end);
	};
	// the spine of a member chain, call chain or TypeScript wrapper (the object of a member access,
	// the callee of a call, the operand of a wrapper) is registered at any depth, so that GetRuneName,
	// TypeScript erasure and the root of a `bind:` member chain see the whole chain; the other
	// operands are registered up to `depth`
	const spine = (A, n, depth) => (n ? registerNode(A, n, Math.max(depth - 1, 0)) : null);
	/**
	 * A sequence expression in a TypeScript wrapper, with the parentheses that enclose it (the AST has
	 * no node for them): `(get, set) as T` is a parenthesized sequence expression after erasure
	 * (bind.early.parens, bind.syntax.ts-erasure).
	 */
	function parenthesized(A, n, depth) {
		const skip = /(?:\s|\/\*[^]*?\*\/|\/\/[^\n]*)*/y;
		skip.lastIndex = n.end;
		skip.test(source);
		const stop = skip.lastIndex + 1; // after the `)`
		// the last `(` with only white space and comments up to the sequence expression
		let start = n.start - 1;
		for (; start >= 0; start--) {
			if (source[start] !== '(') continue;
			skip.lastIndex = start + 1;
			skip.test(source);
			if (skip.lastIndex === n.start) break;
		}
		const inner = spine(A, n, depth);
		const j = js('expression', start, stop);
		const key = `expression:${j.span.start}:${j.span.stop}`;
		if (!fragments.has(key)) register(A, 'expression', start, stop, null);
		fragments.get(key).shape = { paren: { expr: inner } };
		return j;
	}
	function registerNode(A, n, depth) {
		const j = js('expression', n.start, n.end);
		const key = `expression:${j.span.start}:${j.span.stop}`;
		if (!fragments.has(key)) register(A, 'expression', n.start, n.end, null);
		const e = fragments.get(key);
		if (e.shape === 'other') e.shape = shapeOf(A, n, depth);
		return j;
	}
	function literal(n) {
		if (n.regex) return { regexp: { text: n.raw } };
		if (n.bigint !== undefined) return { bigint: { text: n.raw } };
		if (typeof n.value === 'string') return { string: { value: n.value } };
		if (typeof n.value === 'number') return { number: { text: n.raw } };
		if (typeof n.value === 'boolean') return { boolean: { value: n.value } };
		if (n.value === null) return 'null';
		return null;
	}
	function key(A, m, depth) {
		if (m.computed) {
			if (m.property?.type === 'Literal' && literal(m.property)) return { literal: { lit: literal(m.property) } };
			return { computed: { expr: sub(A, m.property, depth) } };
		}
		if (m.property.type === 'PrivateIdentifier') return { privateName: { name: m.property.name } };
		return { name: { name: m.property.name } };
	}
	function shapeOf(A, n, depth) {
		switch (n.type) {
			case 'Identifier':
				return { identifier: { name: n.name } };
			case 'Literal': {
				const l = literal(n);
				return l ? { literal: { lit: l } } : 'other';
			}
			case 'TemplateLiteral':
				return {
					templateLiteral: {
						quasis: n.quasis.map((q) => q.value.cooked ?? q.value.raw),
						exprs: n.expressions.map((e) => sub(A, e, depth))
					}
				};
			case 'SequenceExpression':
				return { sequence: { operands: n.expressions.map((e) => sub(A, e, depth)) } };
			case 'MemberExpression':
				return { member: { object: spine(A, n.object, depth), property: key(A, n, depth), optional: !!n.optional } };
			case 'CallExpression':
				return { call: { callee: spine(A, n.callee, depth), args: n.arguments.map((e) => sub(A, e, depth)), optional: !!n.optional } };
			case 'ChainExpression':
				return { optionalChain: { expr: spine(A, n.expression, depth) } };
			case 'SpreadElement':
				return { spread: { arg: sub(A, n.argument, depth) } };
			case 'FunctionExpression':
			case 'ArrowFunctionExpression':
				return { function: { arrow: n.type === 'ArrowFunctionExpression', async: !!n.async } };
			case 'AssignmentExpression':
				return { assignment: { operator: n.operator, target: sub(A, n.left, depth), value: sub(A, n.right, depth) } };
			case 'AwaitExpression':
				return { await: { arg: sub(A, n.argument, depth) } };
			case 'ArrayExpression':
				return { array: { elements: n.elements.map((e) => (e ? sub(A, e, depth) : null)) } };
			case 'ObjectExpression':
				return {
					object: {
						properties: n.properties.map((p) =>
							p.type === 'SpreadElement'
								? { form: 'spread', key: { name: { name: '' } }, value: sub(A, p.argument, depth) }
								: {
										form: p.kind === 'get' ? 'getter' : p.kind === 'set' ? 'setter' : p.method ? 'method' : p.shorthand ? 'shorthand' : 'init',
										key: p.computed
											? { computed: { expr: sub(A, p.key, depth) } }
											: p.key.type === 'Literal'
												? { literal: { lit: literal(p.key) } }
												: { name: { name: p.key.name } },
										value: sub(A, p.value, depth)
									}
						)
					}
				};
			// patterns have the shape of the corresponding literal of the cover grammar
			case 'ObjectPattern':
				return {
					object: {
						properties: n.properties.map((p) =>
							p.type === 'RestElement'
								? { form: 'spread', key: { name: { name: '' } }, value: sub(A, p.argument, depth) }
								: {
										form: p.shorthand ? 'shorthand' : 'init',
										key: p.computed
											? { computed: { expr: sub(A, p.key, depth) } }
											: p.key.type === 'Literal'
												? { literal: { lit: literal(p.key) } }
												: { name: { name: p.key.name } },
										value: sub(A, p.value, depth)
									}
						)
					}
				};
			case 'ArrayPattern':
				return { array: { elements: n.elements.map((e) => (e ? sub(A, e, depth) : null)) } };
			case 'AssignmentPattern':
				return { assignment: { operator: '=', target: sub(A, n.left, depth), value: sub(A, n.right, depth) } };
			case 'RestElement':
				return { spread: { arg: sub(A, n.argument, depth) } };
			default:
				if (TS_WRAPPERS.has(n.type)) return { tsWrapper: { expr: n.expression.type === 'SequenceExpression' ? parenthesized(A, n.expression, depth) : spine(A, n.expression, depth) } };
				return 'other';
		}
	}

	/** RefSite of every reference of an analysis whose root nodes are `roots`. */
	function computeSites(A, roots) {
		for (const d of A.decls) if (d.node) recordIgnores(d.node);
		for (const l of A.labels ?? []) recordIgnores(l.node);
		const rootSet = new Set(roots);
		const up = (n) => {
			let p = n.__parent;
			while (p && TS_WRAPPERS.has(p.type) && !rootSet.has(n)) {
				n = p;
				p = n.__parent;
			}
			return [n, rootSet.has(n) ? null : p];
		};
		for (const r of A.refs) {
			let cur = r.node;
			const steps = [];
			let parent;
			for (;;) {
				const [c, p] = up(cur);
				cur = c;
				parent = p;
				if (p && p.type === 'MemberExpression' && p.object === cur) {
					steps.push(p.computed ? 'computed' : { member: { name: (p.property.type === 'PrivateIdentifier' ? '#' : '') + p.property.name } });
					cur = p;
					continue;
				}
				if (p && p.type === 'CallExpression' && p.callee === cur) {
					const aw = analyzeAwait(p.arguments);
					steps.push({ callee: { spread: p.arguments.map((a) => a.type === 'SpreadElement'), optional: !!p.optional, awaitInArgs: aw } });
					cur = p;
					continue;
				}
				break;
			}
			// eqTarget: the left-hand side of `=`, or contained in it through member expressions only
			let eqTarget = false;
			{
				let c = r.node;
				let viaMember = false;
				for (;;) {
					const p = c.__parent;
					if (!p) break;
					if (TS_WRAPPERS.has(p.type)) {
						c = p;
						continue;
					}
					if (p.type === 'MemberExpression' && (p.object === c || (p.computed && p.property === c))) {
						viaMember = true;
						c = p;
						continue;
					}
					if (p.type === 'AssignmentExpression' && p.operator === '=' && p.left === c) eqTarget = true;
					break;
				}
			}
			recordIgnores(r.node);
			let storeNameLocal = false;
			if (r.name.startsWith('$') && !r.name.startsWith('$$') && r.name.length > 1) {
				const s0 = r.name.slice(1);
				for (let s = r.scope; s && s.start !== -1; s = s.parent) if (s.names.has(s0)) storeNameLocal = true;
			}
			const site = { steps, parent: classify(A, cur, parent, rootSet), storeNameLocal, eqTarget };
			sites.set(`${cp[r.start]}:${cp[r.end]}`, { span: span(r.start, r.end), site });
		}
		// the name of a class expression as a reference (scope.dollar.class-expression): no step, and
		// whether its store name is declared inside the fragment
		for (const k of A.classes) {
			let storeNameLocal = false;
			for (let s = k.scope; s && s.start !== -1; s = s.parent) if (s.names.has(k.name.slice(1))) storeNameLocal = true;
			sites.set(`${cp[k.start]}:${cp[k.end]}`, { span: span(k.start, k.end), site: { steps: [], parent: 'other', storeNameLocal, eqTarget: false } });
		}
	}
	function analyzeAwait(nodes) {
		let found = false;
		const visit = (n, inFn) => {
			if (!isNode(n) || found) return;
			if (n.type === 'AwaitExpression' && !inFn) {
				found = true;
				return;
			}
			const f = inFn || FUNCTIONS.has(n.type);
			for (const k of Object.keys(n)) {
				if (SKIP_KEYS.has(k)) continue;
				const v = n[k];
				if (Array.isArray(v)) v.forEach((c) => visit(c, f));
				else if (isNode(v)) visit(v, f);
			}
		};
		nodes.forEach((n) => visit(n, false));
		return found;
	}
	function classify(A, cur, p, rootSet) {
		if (!p) return 'root';
		switch (p.type) {
			case 'ChainExpression':
				return 'chain';
			case 'VariableDeclarator':
				if (p.init === cur) {
					const decl = p.__parent;
					// the innermost enclosing scope of the declaration is the scope in which the fragment occurs:
					// no block, function, for, switch, catch or class between it and the fragment root
					const SCOPED = new Set(['BlockStatement', 'StaticBlock', 'ForStatement', 'ForInStatement', 'ForOfStatement', 'SwitchStatement', 'CatchClause', 'ClassBody', ...FUNCTIONS]);
					let top = true;
					for (let q = decl; q && !rootSet.has(q); q = q.__parent) {
						const qp = q.__parent;
						if (!qp || qp.type === 'Program') break;
						if (SCOPED.has(qp.type)) {
							top = false;
							break;
						}
					}
					const target = p.id.type === 'Identifier' ? 'identifier' : p.id.type === 'ObjectPattern' ? 'objectPattern' : 'arrayPattern';
					const kind = decl.kind === 'var' ? 'var_' : decl.kind === 'let' ? 'let_' : 'const_';
					return { declaratorInit: { kind, target, topLevel: !!top } };
				}
				return 'other';
			case 'PropertyDefinition':
				if (p.value === cur) return { classField: { isStatic: !!p.static, computed: !!p.computed } };
				return 'other';
			case 'AssignmentExpression': {
				if (p.right !== cur) return 'other';
				const l = p.left;
				const thisMember = l.type === 'MemberExpression' && l.object.type === 'ThisExpression';
				const validKey = l.type === 'MemberExpression' && (!l.computed || l.property.type === 'Literal');
				const es = p.__parent;
				const body = es?.__parent;
				const fnE = body?.__parent;
				const md = fnE?.__parent;
				const ctor =
					es?.type === 'ExpressionStatement' && es.expression === p && body?.type === 'BlockStatement' &&
					fnE?.type === 'FunctionExpression' && md?.type === 'MethodDefinition' && md.kind === 'constructor';
				return { assignment: { operator: p.operator, thisMember, validKey, constructorStatement: !!ctor } };
			}
			case 'ExpressionStatement': {
				const body = p.__parent;
				const f = body?.__parent;
				const first = body?.type === 'BlockStatement' && body.body[0] === p && f && FUNCTIONS.has(f.type) && f.body === body;
				return { expressionStatement: { firstOfBody: first ? !!f.generator : null } };
			}
			case 'AssignmentPattern': {
				if (p.right !== cur) return 'other';
				const prop = p.__parent;
				const op = prop?.__parent;
				const vd = op?.__parent;
				// the syntactic position only; whether the initializer is a `$props()` rune call is
				// decided by the model (GetRuneName, with the scope of the fragment)
				const inPattern =
					prop?.type === 'Property' && prop.value === p && op?.type === 'ObjectPattern' && vd?.type === 'VariableDeclarator' && vd.id === op && vd.init;
				return { bindableDefault: { propsInit: inPattern ? registerNode(A, vd.init, 1) : null } };
			}
			case 'CallExpression':
				return p.arguments.includes(cur) ? 'argument' : 'other';
			default:
				return 'other';
		}
	}

	/** Analyses a top fragment made of `roots` and registers it. */
	function top(kind, roots, a, b, opts = {}) {
		for (const r of roots) link(r, null);
		const A = analyze(opts.analysisRoots ?? roots);
		computeSites(A, opts.siteRoots ?? roots);
		const j = register(A, kind, a, b, opts.shape ?? null, { topLevel: opts.topLevel });
		if (opts.bound) bound.push({ kind, span: j.span, names: opts.bound.map((id) => ({ name: id.name, span: span(id.start, id.end) })) });
		return { j, A };
	}

	/** A template expression fragment; parentheses around it give the shape `paren`. */
	function expression(e, outerStart, outerEnd) {
		if (!e) return null;
		let a = e.start;
		let b = e.end;
		if (outerStart !== undefined) {
			// the @Expression match: from after `{` to before `}`, without surrounding white space
			// (comments before the first parenthesis and after the last one are no part of it)
			const blank = (/** @type {string} */ s) => s.replace(/\/\*[^]*?\*\/|\/\/[^\n\r\u2028\u2029]*/g, (m) => ' '.repeat(m.length));
			const pre = blank(source.slice(outerStart, e.start));
			const open = pre.length - pre.trimStart().length;
			if (pre[open] === '(') {
				a = outerStart + open;
				b = e.end + blank(source.slice(e.end, outerEnd)).trimEnd().length;
			}
		}
		const wrapped = a !== e.start;
		const stmtLike = { type: 'ExpressionStatement', expression: e, start: e.start, end: e.end };
		link(stmtLike, null);
		const A = analyze([stmtLike]);
		computeSites(A, [e]);
		const j = register(A, 'expression', a, b, wrapped ? null : e);
		if (wrapped) {
			const inner = registerNode(A, e, 3);
			fragments.get(`expression:${j.span.start}:${j.span.stop}`).shape = { paren: { expr: inner } };
		}
		return j;
	}

	function pattern(p, form) {
		if (!p) return null;
		const fake = { type: 'VariableDeclaration', kind: form, declarations: [{ type: 'VariableDeclarator', id: p, init: null, start: p.start, end: p.end }], start: p.start, end: p.end };
		link(fake, null);
		const A = analyze([fake]);
		computeSites(A, [fake]);
		const j = register(A, 'pattern', p.start, p.end, null);
		bound.push({ kind: 'pattern', span: j.span, names: boundIds(p).map((id) => ({ name: id.name, span: span(id.start, id.end) })) });
		return j;
	}

	// ---------- scripts ----------
	function staticAttrs(attrs) {
		return attrs.map((a) => ({
			name: a.name,
			value: a.value === true ? null : Array.isArray(a.value) ? a.value.map((t) => t.data ?? '').join('') : null,
			span: span(a.start, a.end)
		}));
	}
	function ident(id) {
		return { name: id.name, span: span(id.start, id.end) };
	}
	function topLevelItems(program) {
		const items = [];
		for (const st of program.body) {
			const code = js('statement', st.start, st.end);
			let node = st;
			let exported = false;
			if (st.type === 'ExportNamedDeclaration' && st.declaration) {
				node = st.declaration;
				exported = true;
			}
			if (st.type === 'ExportNamedDeclaration' && st.exportKind === 'type') {
				items.push({ typeOnly: { code } });
				continue;
			}
			if (node.declare) {
				items.push({ typeOnly: { code } });
				continue;
			}
			switch (node.type) {
				case 'VariableDeclaration':
					items.push({
						variableDecl: {
							kind: node.kind === 'var' ? 'var_' : node.kind === 'let' ? 'let_' : 'const_',
							declarators: node.declarations.map((d) => ({
								pattern: js('pattern', d.id.start, d.id.end),
								names: boundIds(d.id).map(ident),
								init: d.init ? js('expression', d.init.start, d.init.end) : null
							})),
							exported,
							code
						}
					});
					break;
				case 'FunctionDeclaration':
					items.push({ functionDecl: { name: ident(node.id), async: !!node.async, generator: !!node.generator, exported, code } });
					break;
				case 'ClassDeclaration':
					items.push({ classDecl: { name: ident(node.id), exported, code } });
					break;
				case 'ImportDeclaration':
					items.push({
						importDecl: {
							source: String(node.source.value),
							typeOnly: node.importKind === 'type',
							code,
							specifiers: node.specifiers.map((s) =>
								s.type === 'ImportDefaultSpecifier'
									? { defaultImport: { localName: ident(s.local) } }
									: s.type === 'ImportNamespaceSpecifier'
										? { namespaceImport: { localName: ident(s.local) } }
										: {
												named: {
													imported: s.imported.type === 'Identifier' ? s.imported.name : `"${s.imported.value}"`,
													localName: ident(s.local),
													typeOnly: s.importKind === 'type'
												}
											}
							)
						}
					});
					break;
				case 'ExportNamedDeclaration':
					items.push({
						exportNamed: {
							specifiers: node.specifiers.map((s) => ({
								localName: s.local.name ?? String(s.local.value),
								exported: s.exported.name ?? String(s.exported.value),
								typeOnly: s.exportKind === 'type',
								span: span(s.start, s.end)
							})),
							source: node.source ? String(node.source.value) : null,
							code
						}
					});
					break;
				case 'ExportAllDeclaration':
					items.push({ exportAll: { source: String(node.source.value), exported: node.exported ? (node.exported.name ?? String(node.exported.value)) : null, code } });
					break;
				case 'ExportDefaultDeclaration':
					items.push({ exportDefault: { value: js('expression', node.declaration.start, node.declaration.end), code } });
					break;
				case 'LabeledStatement': {
					const body = node.body;
					// the identifiers of the left-hand side of `$: lhs = e` (sec-legacy-reactive-implicit)
					if (node.label.name === '$' && body.type === 'ExpressionStatement' && body.expression.type === 'AssignmentExpression' && body.expression.operator === '=' && ['Identifier', 'ObjectPattern', 'ArrayPattern'].includes(body.expression.left.type))
						bound.push({ kind: 'statement', span: span(body.start, body.end), names: boundIds(body.expression.left).map(ident) });
					items.push({ labeled: { label: node.label.name, body: js('statement', body.start, body.end), code } });
					break;
				}
				default:
					if (node.type.startsWith('TS')) items.push({ typeOnly: { code } });
					else items.push({ statement: { code } });
			}
		}
		return items;
	}
	/**
	 * The `var` declarations that declare in the scope of the script, for the names whose last
	 * declarator in source order is nested in a block or control-flow statement, or is not the first
	 * one at the top level (sec-scope-tree item 4): items with an empty code fragment that stand
	 * before the statements, because the scope of the model takes the first declaration of a name and
	 * IsStoreSubscriptionCandidate step 4 (sec-isstoresubscriptioncandidate) takes the initializer of
	 * the last declarator. Their fragments are inside the fragment of the statement.
	 */
	function hoistedVars(A, program) {
		const last = new Map();
		const count = new Map();
		for (const d of A.decls) {
			if (d.form !== 'var_' || d.scope.start !== -1) continue;
			last.set(d.name, d);
			count.set(d.name, (count.get(d.name) ?? 0) + 1);
		}
		const top = new Set();
		for (const st of program.body) {
			const n = st.type === 'ExportNamedDeclaration' && st.declaration ? st.declaration : st;
			if (n.type === 'VariableDeclaration') for (const d of n.declarations) for (const id of boundIds(d.id)) top.add(id);
		}
		const out = [];
		const hoist = (n, start, end, names) => {
			const at = program.start;
			register({ decls: [], refs: [], awaits: [] }, 'statement', at, at, null);
			out.push({
				variableDecl: {
					kind: 'var_',
					declarators: [{ pattern: js('pattern', start, end), names, init: n?.init ? registerNode(A, n.init, 3) : null }],
					exported: false,
					code: js('statement', at, at)
				}
			});
		};
		for (const d of last.values()) {
			if (top.has(d.node) && count.get(d.name) === 1) continue;
			let n = d.node;
			while (n && n.type !== 'VariableDeclarator') n = n.__parent;
			hoist(n, d.start, d.end, [ident(d.node)]);
		}
		// a nested declarator whose pattern declares no name (`if (x) var [] = $props()`)
		const nested = (n, top) => {
			if (!n || typeof n !== 'object') return;
			if (Array.isArray(n)) return n.forEach((m) => nested(m, top));
			if (typeof n.type !== 'string' || /Function|^Class/.test(n.type)) return;
			if (n.type === 'VariableDeclaration') {
				if (n.kind === 'var' && !top)
					for (const d of n.declarations)
						if (boundIds(d.id).length === 0) {
							register(A, 'pattern', d.id.start, d.id.end, null);
							fragments.get(`pattern:${cp[d.id.start]}:${cp[d.id.end]}`).shape = shapeOf(A, d.id, 4);
							hoist(d, d.id.start, d.id.end, []);
						}
				return;
			}
			if (n.type.endsWith('Expression')) return;
			for (const [k, v] of Object.entries(n)) if (k !== '__parent') nested(v, false);
		};
		for (const st of program.body) nested(st.type === 'ExportNamedDeclaration' && st.declaration ? st.declaration : st, true);
		return out;
	}
	function script(s) {
		if (!s) return null;
		const program = s.content;
		link(program, null);
		const instance = !(s.context === 'module' || (s.attributes ?? []).some((a) => a.name === 'module' || (a.name === 'context' && Array.isArray(a.value) && a.value.some((t) => t.data === 'module'))));
		const A = analyze(program.body, { instance });
		computeSites(A, program.body);
		const items = [...hoistedVars(A, program), ...topLevelItems(program)];
		const content = register(A, 'program', program.start, program.end, null, { topLevel: items });
		for (const st of program.body) {
			register(A, 'statement', st.start, st.end, null);
			const node = st.type === 'ExportNamedDeclaration' && st.declaration ? st.declaration : st;
			if (node.type === 'VariableDeclaration')
				for (const d of node.declarations) {
					register(A, 'pattern', d.id.start, d.id.end, null);
					fragments.get(`pattern:${cp[d.id.start]}:${cp[d.id.end]}`).shape = shapeOf(A, d.id, 4);
					if (d.init) {
						register(A, 'expression', d.init.start, d.init.end, null);
						fragments.get(`expression:${cp[d.init.start]}:${cp[d.init.end]}`).shape = shapeOf(A, d.init, 4);
					}
				}
		}
		return { span: span(s.start, s.end), attributes: staticAttrs(s.attributes), content, body: items };
	}

	// ---------- template ----------
	const quoteAt = (i) => {
		while (i < source.length && /\s/.test(source[i])) i++;
		return source[i] === '"' ? 'double' : source[i] === "'" ? 'single' : 'unquoted';
	};
	function chunk(c) {
		if (c.type === 'Text') return { text: { raw: c.raw, data: c.data, span: span(c.start, c.end) } };
		return { expression: { expr: expression(c.expression, c.start + 1, c.end - 1), span: span(c.start, c.end) } };
	}
	function attrValue(v, nameEnd, attrStart) {
		if (v === true) return 'boolean';
		if (!Array.isArray(v)) {
			const shorthand = source[attrStart] === '{';
			return { expression: { expr: expression(v.expression, v.start + 1, v.end - 1), shorthand, span: span(v.start, v.end) } };
		}
		const eq = source.indexOf('=', nameEnd);
		return { chunks: { quote: quoteAt(eq + 1), chunks: v.map(chunk) } };
	}
	const DIRECTIVES = {
		BindDirective: ['bind', 'bind'],
		OnDirective: ['on', 'on'],
		ClassDirective: ['class_', 'class'],
		StyleDirective: ['style', 'style'],
		UseDirective: ['use', 'use'],
		AnimateDirective: ['animate', 'animate'],
		LetDirective: ['let_', 'let']
	};
	function attrItem(a) {
		const nameEnd = a.name_loc ? a.name_loc.end.character : a.start + (a.name?.length ?? 0);
		switch (a.type) {
			case 'Attribute':
				return {
					attribute: { a: {
						name: a.name,
						nameSpan: span(a.name_loc ? a.name_loc.start.character : a.start, nameEnd),
						value: attrValue(a.value, nameEnd, a.start),
						span: span(a.start, a.end)
					} }
				};
			case 'SpreadAttribute':
				return { spread: { expr: expression(a.expression), span: span(a.start, a.end) } };
			case 'AttachTag': {
				const at = source.indexOf('@attach', a.start) + '@attach'.length;
				return { attach: { expr: expression(a.expression, at, a.end - 1), span: span(a.start, a.end) } };
			}
			default: {
				let kind;
				let prefix;
				if (a.type === 'TransitionDirective') {
					kind = a.intro && a.outro ? 'transition' : a.intro ? 'in_' : 'out';
					prefix = a.intro && a.outro ? 'transition' : a.intro ? 'in' : 'out';
				} else if (DIRECTIVES[a.type]) [kind, prefix] = DIRECTIVES[a.type];
				else throw new Unsupported(`attribute ${a.type}`);
				const head = `${prefix}:${a.name}${a.modifiers.map((m) => '|' + m).join('')}`;
				const text = source.slice(a.start, a.end);
				let headEnd = text.startsWith(head) ? a.start + head.length : a.start + text.search(/[\s=]|$/);
				let i = headEnd;
				while (i < a.end && /\s/.test(source[i])) i++;
				const hasValue = source[i] === '=';
				let value = null;
				if (hasValue) {
					if (a.type === 'StyleDirective') value = attrValue(a.value, headEnd, a.start);
					else if (a.expression) {
						const q = quoteAt(i + 1);
						let j = i + 1;
						while (/\s/.test(source[j])) j++;
						if (q === 'unquoted') {
							value = { expression: { expr: expression(a.expression, j + 1, a.end - 1), shorthand: false, span: span(j, a.end) } };
						} else {
							value = { chunks: { quote: q, chunks: [{ expression: { expr: expression(a.expression, j + 2, a.end - 2), span: span(j + 1, a.end - 1) } }] } };
						}
					}
				}
				if (a.type === 'LetDirective' && a.expression) {
					const ids = [];
					const walkE = (e) => {
						if (!e) return;
						if (e.type === 'Identifier') ids.push(e);
						else if (e.type === 'ObjectExpression' || e.type === 'ObjectPattern') e.properties.forEach((q) => walkE(q.type === 'Property' ? q.value : q.argument));
						else if (e.type === 'ArrayExpression' || e.type === 'ArrayPattern') e.elements.forEach(walkE);
						else if (e.type === 'AssignmentPattern' || e.type === 'AssignmentExpression') walkE(e.left);
						else if (e.type === 'RestElement' || e.type === 'SpreadElement') walkE(e.argument);
					};
					walkE(a.expression);
					bound.push({ kind: 'expression', span: span(a.expression.start, a.expression.end), names: ids.map((id) => ({ name: id.name, span: span(id.start, id.end) })) });
				}
				return {
					directive: { d: {
						kind,
						name: a.name,
						modifiers: a.modifiers,
						value,
						nameSpan: span(a.start, a.name_loc ? a.name_loc.end.character : headEnd),
						span: span(a.start, a.end)
					} }
				};
			}
		}
	}
	const SPECIAL = {
		SvelteHead: 'head',
		SvelteWindow: 'window',
		SvelteDocument: 'document',
		SvelteBody: 'body',
		SvelteElement: 'element',
		SvelteBoundary: 'boundary',
		SvelteComponent: 'component',
		SvelteSelf: 'self',
		SvelteFragment: 'fragment'
	};
	const VOID = new Set(['area', 'base', 'br', 'col', 'command', 'embed', 'hr', 'img', 'input', 'keygen', 'link', 'meta', 'param', 'source', 'track', 'wbr']);
	function element(n) {
		let form;
		const ph = placeholder(n);
		if (ph === 'options') form = 'options';
		else if (ph) form = { special: { kind: ph } };
		else if (n.type === 'RegularElement' || n.type === 'TitleElement' || n.type === 'SlotElement') form = 'regular';
		else if (n.type === 'Component') form = 'component';
		else if (SPECIAL[n.type]) form = { special: { kind: SPECIAL[n.type] } };
		else throw new Unsupported(`element ${n.type}`);
		const attributes = n.attributes.map(attrItem);
		if (n.type === 'SvelteElement' && n.tag) {
			const t = n.tag;
			const isExpr = source[t.start - 1] === '{' || source.slice(n.start, t.start).trimEnd().endsWith('{');
			let value = isExpr
				? { expression: { expr: expression(t, t.start, t.end), shorthand: false, span: span(t.start - 1, t.end + 1) } }
				: { chunks: { quote: 'double', chunks: [{ text: { raw: source.slice(t.start, t.end), data: String(t.value ?? ''), span: span(t.start, t.end) } }] } };
			// the reference parser keeps only the first expression of a value with several chunks
			// (`this={a}{b}`, `this="{a}x"`): read the chunks of the value from the source text
			if (isExpr) {
				let j = t.start - 1;
				while (j > n.start && /[\s{"']/.test(source[j])) j--;
				if (source[j] === '=') {
					let k = j + 1;
					while (/\s/.test(source[k])) k++;
					const q = source[k] === '"' || source[k] === "'" ? source[k] : null;
					let i = q ? k + 1 : k;
					const parts = [];
					while (i < n.end) {
						if (q ? source[i] === q : /[\s>]/.test(source[i]) || source.startsWith('/>', i)) break;
						if (source[i] === '{') {
							let depth = 0;
							let e = i;
							for (; e < n.end; e++) {
								if (source[e] === '{') depth++;
								else if (source[e] === '}' && --depth === 0) break;
							}
							parts.push({ kind: 'expr', a: i, b: e + 1 });
							i = e + 1;
						} else {
							let e = i;
							while (e < n.end && source[e] !== '{' && !(q ? source[e] === q : /[\s>]/.test(source[e]) || source.startsWith('/>', e))) e++;
							parts.push({ kind: 'text', a: i, b: e });
							i = e;
						}
					}
					if (parts.length > 1 || q) {
						const chunks = parts.map((p) => {
							if (p.kind === 'text') return { text: { raw: source.slice(p.a, p.b), data: source.slice(p.a, p.b), span: span(p.a, p.b) } };
							const inner = source.slice(p.a + 1, p.b - 1);
							const lead = inner.length - inner.trimStart().length;
							const trail = inner.length - inner.trimEnd().length;
							const expr = p.a < t.start && t.end < p.b ? expression(t, p.a + 1, p.b - 1) : js('expression', p.a + 1 + lead, p.b - 1 - trail);
							return { expression: { expr, span: span(p.a, p.b) } };
						});
						value = { chunks: { quote: q === '"' ? 'double' : q === "'" ? 'single' : 'unquoted', chunks } };
					}
				}
			}
			attributes.unshift({ attribute: { a: { name: 'this', nameSpan: span(t.start, t.start), value, span: span(t.start, t.end) } } });
		}
		if (n.type === 'SvelteComponent' && n.expression) {
			const t = n.expression;
			attributes.unshift({ attribute: { a: { name: 'this', nameSpan: span(t.start, t.start), value: { expression: { expr: expression(t), shorthand: false, span: span(t.start, t.end) } }, span: span(t.start, t.end) } } });
		}
		const text = source.slice(n.start, n.end);
		const ending = text.endsWith('/>') ? 'selfClosing' : text.endsWith(`</${n.name}>`) || /<\/[^>]*>$/.test(text) ? 'endTag' : VOID.has(n.name) ? 'void' : 'implicit';
		const nameStart = n.start + 1;
		return {
			form,
			name: ph ? `svelte:${ph}` : n.name,
			nameSpan: span(nameStart, nameStart + n.name.length),
			attributes,
			children: fragment(n.fragment),
			ending,
			span: span(n.start, n.end)
		};
	}
	function fragment(f) {
		return f ? f.nodes.map(node) : [];
	}
	function ifBranches(n, branches) {
		branches.push({ test: expression(n.test), body: fragment(n.consequent), span: span(n.start, n.consequent ? n.end : n.end) });
		const alt = n.alternate;
		if (alt && alt.nodes.length === 1 && alt.nodes[0].type === 'IfBlock' && alt.nodes[0].elseif) return ifBranches(alt.nodes[0], branches);
		return alt ? fragment(alt) : null;
	}
	function node(n) {
		switch (n.type) {
			case 'Text':
				return { text: { t: { raw: n.raw, data: n.data, span: span(n.start, n.end) } } };
			case 'Comment':
				return { comment: { c: { data: n.data, span: span(n.start, n.end) } } };
			case 'ExpressionTag':
				return { expressionTag: { t: { expr: expression(n.expression, n.start + 1, n.end - 1), span: span(n.start, n.end) } } };
			case 'HtmlTag':
				return { htmlTag: { t: { expr: expression(n.expression), span: span(n.start, n.end) } } };
			case 'RenderTag':
				return { renderTag: { t: { expr: expression(n.expression), span: span(n.start, n.end) } } };
			case 'ConstTag': {
				const d = n.declaration.declarations[0];
				return { constTag: { t: { pattern: pattern(d.id, 'const'), init: expression(d.init), span: span(n.start, n.end) } } };
			}
			case 'DebugTag': {
				const ids = n.identifiers;
				let expr = null;
				if (ids.length === 1) expr = expression(ids[0]);
				else if (ids.length > 1) {
					const seq = { type: 'SequenceExpression', expressions: ids, start: ids[0].start, end: ids[ids.length - 1].end };
					expr = expression(seq);
				}
				return { debugTag: { t: { expr, span: span(n.start, n.end) } } };
			}
			case 'DeclarationTag': {
				const d = n.declaration;
				const { j } = top('declaration', [d], d.start, d.end, { bound: boundIds(d) });
				return { declarationTag: { t: { declaration: j, span: span(n.start, n.end) } } };
			}
			case 'IfBlock': {
				const branches = [];
				const alternate = ifBranches(n, branches);
				return { ifBlock: { b: { branches, alternate, span: span(n.start, n.end) } } };
			}
			case 'EachBlock': {
				let index = null;
				if (n.index) {
					const from = n.context ? n.context.end : n.expression.end;
					const m = new RegExp(`,\\s*(${n.index.replace(/\$/g, '\\$')})`).exec(source.slice(from, n.end));
					const at = m ? from + m.index + m[0].length - n.index.length : from;
					index = { name: n.index, span: span(at, at + n.index.length) };
				}
				return {
					eachBlock: {
						b: {
							expression: expression(n.expression),
							context: n.context ? pattern(n.context, 'let') : null,
							index,
							key: n.key ? expression(n.key) : null,
							body: fragment(n.body),
							fallback: n.fallback ? fragment(n.fallback) : null,
							span: span(n.start, n.end)
						}
					}
				};
			}
			case 'AwaitBlock': {
				const clause = (pat, f, inOpen) => {
					if (!f) return null;
					// the `{` of `{:then` / `{:catch`: the last one before the pattern (an object pattern starts with its own `{`)
					const at = pat ? source.lastIndexOf('{', pat.start - 1) : (f.nodes[0]?.start ?? n.start);
					return { pattern: pat ? pattern(pat, 'let') : null, body: fragment(f), inOpeningTag: inOpen, span: span(at, n.end) };
				};
				return {
					awaitBlock: {
						b: {
							expression: expression(n.expression),
							pending: n.pending ? fragment(n.pending) : null,
							thenClause: clause(n.value, n.then, !n.pending && source.slice(n.start, n.value?.start ?? n.start).startsWith('{#await')),
							catchClause: clause(n.error, n.catch, false),
							span: span(n.start, n.end)
						}
					}
				};
			}
			case 'KeyBlock':
				return { keyBlock: { b: { expression: expression(n.expression), body: fragment(n.fragment), span: span(n.start, n.end) } } };
			case 'SnippetBlock': {
				const ps = n.parameters;
				let a;
				let b;
				if (ps.length) {
					a = ps[0].start;
					b = ps[ps.length - 1].end;
				} else {
					a = source.indexOf('(', n.expression.end) + 1;
					b = a;
				}
				const fakeFn = { type: 'ArrowFunctionExpression', params: ps, body: { type: 'BlockStatement', body: [], start: b, end: b }, start: a, end: b };
				const holder = { type: 'ExpressionStatement', expression: fakeFn, start: a, end: b };
				link(holder, null);
				const A = analyze([holder]);
				computeSites(A, ps);
				// the parameters are declared in the snippet scope, at depth 0 of the fragment
				for (const d of A.decls) if (d.form === 'parameter') d.fns = [];
				const params = register(A, 'parameters', a, b, null);
				const ids = ps.flatMap((p) => boundIds(p));
				bound.push({ kind: 'parameters', span: params.span, names: ids.map((id) => ({ name: id.name, span: span(id.start, id.end) })) });
				return {
					snippetBlock: {
						b: {
							name: ident(n.expression),
							typeParameters: n.typeParams ?? null,
							parameters: params,
							body: fragment(n.body),
							span: span(n.start, n.end)
						}
					}
				};
			}
			default:
				if (n.type in SPECIAL || n.type.endsWith('Element') || n.type === 'Component') return { element: { e: element(n) } };
				throw new Unsupported(`node ${n.type}`);
		}
	}

	const scripts = [];
	if (ast.module) scripts.push(script(ast.module));
	if (ast.instance) scripts.push(script(ast.instance));
	scripts.sort((x, y) => x.span.start - y.span.start);
	const ts = [ast.module, ast.instance].some((s) => s && s.attributes.some((a) => a.name === 'lang' && Array.isArray(a.value) && a.value.some((t) => t.data === 'ts')));
	const styles = ast.css
		? [{ span: span(ast.css.start, ast.css.end), attributes: staticAttrs(ast.css.attributes ?? []), content: span(ast.css.content.start, ast.css.content.end), sheet: { children: [], span: span(ast.css.content.start, ast.css.content.end) } }]
		: [];
	// placeholder `svelte:options` elements at the top level are the options elements of the
	// component; nested ones stay in the template (options.element.placement)
	const rootNodes = ast.fragment.nodes.filter((n) => placeholder(n) !== 'options');
	const optionsEls = metaPlaceholders
		? ast.fragment.nodes.filter((n) => placeholder(n) === 'options').map(element)
		: ast.options
		? [
				{
					form: 'options',
					name: 'svelte:options',
					nameSpan: span(ast.options.start + 1, ast.options.start + 15),
					attributes: ast.options.attributes.map(attrItem),
					children: [],
					ending: 'selfClosing',
					span: span(ast.options.start, ast.options.end)
				}
			]
		: [];
	const component = {
		source: source.replace(/^﻿/, ''),
		ts,
		scripts,
		styles,
		options: optionsEls,
		fragment: rootNodes.map(node)
	};
	return {
		component,
		syntax: { externals: [], fragments: [...fragments.values()] },
		static: {
			bound,
			sites: [...sites.values()],
			labels: labelsOut,
			ignores: [...ignoresOut.values()],
			unicode: unicodeEntries(source),
			classNames: classOut,
			scopes: [...scopesOut.values()],
			arrowAwaits: [...arrowOut.values()],
			forAwaits: forAwaitOut,
			assigns: assignsOut
		},
		options: {
			runes: options.runes ?? null,
			customElement: !!options.customElement,
			experimentalAsync: !!options.experimental?.async
		},
		localConst: [...localConstOut.values()],
		forHeads: [...forHeadsOut.values()]
	};
}
