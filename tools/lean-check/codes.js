/**
 * The compile codes of the Lean model that `check` does not decide (formal/lean/SvelteStatic/
 * CodesRules.lean and CodesCss.lean, `svelte-model check-codes`) in the differential test
 * (tools/lean-check-diff.js) and in the generated tests (tools/gen-lean-static-codes-tests.js).
 * See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-codes).
 *
 * `codesExtras` computes the inputs of `check-codes` that `check` does not have, from the source
 * text and the reference parser (`parse` of `svelte/compiler`):
 *   - the style sheet (`SvelteCore.StyleSheet`), which the Lean front end does not construct;
 *   - deeper expression shapes for the attribute values of `<svelte:options>` (ReadCustomElementOption
 *     reads object literals to depth 4; tools/lean-check/convert.js stops at depth 3);
 *   - the answers of the oracle `JsCodes` (`CodesTable`): the identifiers bound inside rest
 *     elements of each block context patterns, which parameters of snippet parameter lists are
 *     rest elements, the TypeScript constructs of sec-typescript-early-errors with the classes of
 *     the statements of namespace bodies, the string literals and template literal elements with
 *     their values, and the JavaScript `svelte-ignore` comments with the fragment of the node they
 *     precede (not trailing comments, markup.ignore.script-trailing);
 *   - the compile options object (`OptValue`), with the options the harness sets (`filename`,
 *     `generate`, `dev`), functions evaluated with `{ filename }`, and the warning codes that a
 *     `warningFilter` function filters out.
 * These are ECMAScript, TypeScript and CSS facts, computed by the reference parser and the
 * JavaScript engine: they are data (oracle answers), not the analysis of the reference compiler.
 *
 * `codesPass` runs `check-codes` on the rows of the differential test and on the tests that the
 * main pass leaves out only because of their compile options, and compares the codes of `Code`
 * and `XCode` with the expected ones, with the rules of the main pass.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync, execFileSync } from 'node:child_process';
import { pathToFileURL } from 'node:url';
import { parse } from 'svelte/compiler';
import * as acorn from 'acorn';
import { convert, metaPlaceholderSource } from './convert.js';
import { TSParser } from '../../grammar/reference.js';

/** UTF-16 offset -> code point offset. */
function cpMap(source) {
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

const COMBINATORS = { ' ': 'descendant', '>': 'child', '+': 'nextSibling', '~': 'subsequentSibling', '||': 'column' };
const MATCHERS = { '=': 'equals', '~=': 'includes', '|=': 'dashMatch', '^=': 'prefixMatch', '$=': 'suffixMatch', '*=': 'substringMatch' };

/** The style sheet of the reference parser's `css` node as a `SvelteCore.StyleSheet`. */
export function styleSheet(css, span) {
	const list = (l) => ({ selectors: l.children.map(complex), span: span(l.start, l.end) });
	const complex = (c) => ({ relatives: c.children.map(relative), span: span(c.start, c.end) });
	const relative = (r) => ({
		combinator: r.combinator ? COMBINATORS[r.combinator.name] ?? 'descendant' : null,
		selectors: r.selectors.map(simple),
		span: span(r.start, r.end)
	});
	const simple = (s) => {
		const sp = span(s.start, s.end);
		switch (s.type) {
			case 'NestingSelector':
				return { nesting: { span: sp } };
			case 'TypeSelector':
				return { type: { name: s.name, ns: null, span: sp } };
			case 'IdSelector':
				return { id: { name: s.name, span: sp } };
			case 'ClassSelector':
				return { class_: { name: s.name, span: sp } };
			case 'AttributeSelector':
				return { attribute: { name: s.name, matcher: s.matcher ? MATCHERS[s.matcher] ?? null : null, value: s.value ?? null, flags: s.flags ?? '', span: sp } };
			case 'PseudoClassSelector':
				return { pseudoClass: { name: s.name, args: s.args ? list(s.args) : null, span: sp } };
			case 'PseudoElementSelector':
				return { pseudoElement: { name: s.name, args: s.args ? list(s.args) : null, span: sp } };
			case 'Nth':
				return { nth: { text: s.value, span: sp } };
			case 'Percentage':
				return { percentage: { text: s.value, span: sp } };
			default:
				throw new Error(`css selector ${s.type}`);
		}
	};
	const node = (n) => {
		if (n.type === 'Rule') return { rule: { r: { prelude: list(n.prelude), block: n.block.children.map(node), span: span(n.start, n.end) } } };
		if (n.type === 'Atrule') return { atRule: { a: { name: n.name, prelude: n.prelude, block: n.block ? n.block.children.map(node) : null, span: span(n.start, n.end) } } };
		return { declaration: { d: { property: n.property, value: n.value, span: span(n.start, n.end) } } };
	};
	return { children: css.children.map(node), span: span(css.content.start, css.content.end) };
}

/** Walk every ESTree node below `n`. */
function walk(n, f, parent = null) {
	if (!n || typeof n !== 'object') return;
	if (Array.isArray(n)) return n.forEach((x) => walk(x, f, parent));
	if (typeof n.type === 'string') {
		if (f(n, parent) === false) return;
	}
	for (const k of Object.keys(n)) {
		if (k === 'metadata' || k === 'loc' || k === 'parent' || k === '__parent' || k === 'leadingComments' || k === 'trailingComments') continue;
		const v = n[k];
		if (v && typeof v === 'object') walk(v, f, typeof n.type === 'string' ? n : parent);
	}
}

/** The types of the nodes of the template that are not ESTree nodes (the reference parser's
 * template nodes); below them, every node with a string `type` is the root of a JavaScript fragment. */
const TEMPLATE_NODE = /^(Root|Fragment|Text|Comment|ExpressionTag|[A-Za-z]+Tag|IfBlock|EachBlock|AwaitBlock|KeyBlock|SnippetBlock|RegularElement|Component|SlotElement|TitleElement|Svelte[A-Za-z]+|Attribute|SpreadAttribute|[A-Za-z]+Directive|StyleSheet|Script)$/;

/** A lone surrogate as U+FFFD (the values of string literals are sent as JSON). */
const wellFormed = (v) => (typeof v.toWellFormed === 'function' ? v.toWellFormed() : v);

/** The answers of `JsCodes` and the other extras of one source text (see the file comment). */
export function codesExtras(source, { filename = '/main.svelte', compileOptions = {}, warningCodes = [] } = {}) {
	const out = { codes: { rests: [], params: [], ts: [], strings: [], comments: [] }, sheet: null, shapes: [], ignores: [], nodeSpans: [], compileOptions: optValue(withHarness(compileOptions, filename), filename), filtered: filteredCodes(compileOptions, warningCodes, filename) };
	let ast;
	try {
		ast = parse(source, { modern: true });
	} catch {
		try {
			ast = parse(metaPlaceholderSource(source), { modern: true });
		} catch {
			return out;
		}
	}
	const cp = cpMap(source);
	const span = (a, b) => ({ start: cp[a], stop: cp[b] });
	if (ast.css) {
		try {
			out.sheet = styleSheet(ast.css, span);
		} catch {}
	}
	// the roots of the JavaScript fragments of the template, with the kind of their fragment
	// (`JsKind`): the context patterns of each blocks and the values of await clauses are patterns,
	// the parameters of a snippet are one parameter list, a const tag is a pattern and an expression
	const roots = [];
	const addRoot = (kind, nodes) => nodes.length && roots.push({ kind, start: nodes[0].start, end: nodes[nodes.length - 1].end, nodes });
	const walkTemplate = (n, parent, field) => {
		if (!n || typeof n !== 'object') return;
		if (Array.isArray(n)) {
			if (parent?.type === 'SnippetBlock' && field === 'parameters') return void addRoot('parameters', n);
			return n.forEach((x) => walkTemplate(x, parent, field));
		}
		if (typeof n.type === 'string' && !TEMPLATE_NODE.test(n.type)) {
			if (typeof n.start !== 'number') return;
			if (parent?.type === 'ConstTag' && n.type === 'VariableDeclaration') {
				for (const d of n.declarations) {
					addRoot('pattern', [d.id]);
					if (d.init) addRoot('expression', [d.init]);
				}
				return;
			}
			const pattern = (parent?.type === 'EachBlock' && field === 'context') || (parent?.type === 'AwaitBlock' && (field === 'value' || field === 'error'));
			return void addRoot(pattern ? 'pattern' : 'expression', [n]);
		}
		for (const k of Object.keys(n)) {
			if (k === 'metadata' || k === 'loc' || k === 'parent' || k === 'leadingComments' || k === 'trailingComments') continue;
			walkTemplate(n[k], n, k);
		}
	};
	walkTemplate(ast.fragment, null, null);
	// template: each contexts, snippet parameters, the expressions of render tags and options attributes
	walk(ast.fragment, (n) => {
		if (n.type === 'EachBlock' && n.context) {
			const names = [];
			walk(n.context, (m) => {
				if (m.type === 'RestElement')
					walk(m.argument, (id, p) => {
						if (id.type === 'Identifier' && !(p && p.type === 'Property' && p.key === id && !p.shorthand) && !(p && p.type === 'AssignmentPattern' && p.right === id))
							names.push({ name: id.name, span: span(id.start, id.end) });
					});
			});
			if (names.length) out.codes.rests.push({ kind: 'pattern', span: span(n.context.start, n.context.end), names });
		}
		if (n.type === 'SnippetBlock' && n.parameters?.length) {
			const ps = n.parameters;
			out.codes.params.push({ kind: 'parameters', span: span(ps[0].start, ps[ps.length - 1].end), rests: ps.map((q) => q.type === 'RestElement') });
		}
		if (n.type === 'RenderTag') deepShapes(n.expression, span, source, out.shapes);
	});
	if (ast.options) {
		for (const a of ast.options.attributes ?? []) {
			const v = a.value;
			const e = v && !Array.isArray(v) && v.type === 'ExpressionTag' ? v.expression : Array.isArray(v) && v.length === 1 && v[0].type === 'ExpressionTag' ? v[0].expression : null;
			if (e) deepShapes(e, span, source, out.shapes);
		}
	}
	// the JavaScript fragments: the top-level statements of the scripts and the roots of the template
	const units = [];
	for (const s of [ast.module, ast.instance]) {
		if (!s) continue;
		for (const st of s.content.body) units.push({ kind: 'statement', start: st.start, end: st.end, nodes: [st], script: s });
	}
	units.push(...roots);
	// the start and end positions of the ESTree nodes of every fragment
	const starts = new Map();
	const ends = new Set();
	for (const u of units)
		walk(u.nodes, (m) => {
			if (typeof m.start !== 'number') return;
			if (!starts.has(m.start)) starts.set(m.start, u);
			ends.add(m.end);
		});
	// the comments: a comment that follows the end of a node with only `,`, `)`, spaces and tabs in
	// between is a trailing comment of that node (markup.ignore.script-trailing); a comment that is
	// not trailing precedes the node that starts after it with only white space and other comments
	// in between (markup.ignore.script, sec-svelte-ignore-scope), if there is one
	const comments = [...(ast.comments ?? [])].sort((a, b) => a.start - b.start);
	const byStart = new Map(comments.map((c) => [c.start, c]));
	const skip = (pos) => {
		for (;;) {
			while (pos < source.length && /\s/.test(source[pos])) pos++;
			const nx = byStart.get(pos);
			if (nx) pos = nx.end;
			else return pos;
		}
	};
	const trailing = (c) => {
		for (let q = c.start; ; q--) {
			if (ends.has(q)) return true;
			if (q === 0 || !/[,) \t]/.test(source[q - 1])) return false;
		}
	};
	const leadMap = new Map();
	for (const c of comments) {
		if (trailing(c)) continue;
		const pos = skip(c.end);
		if (!leadMap.has(pos)) leadMap.set(pos, []);
		leadMap.get(pos).push(c);
	}
	// string literals and TypeScript constructs, per fragment; the comments that precede each node or
	// an enclosing node of its fragment, without trailing comments (`JsStatic.ignores`)
	const seen = new Set();
	for (const u of units) {
		const ukey = { kind: u.kind, span: span(u.start, u.end) };
		const literals = [];
		const constructs = [];
		const add = (m, kind, ambient) => constructs.push({ kind, span: span(m.start, m.end), ambient });
		const stack = [];
		const visit = (m, ambient) => {
			if (!m || typeof m !== 'object') return;
			if (Array.isArray(m)) return m.forEach((x) => visit(x, ambient));
			if (typeof m.type !== 'string') return;
			stack.unshift(m);
			try {
				visitNode(m, ambient);
			} finally {
				stack.shift();
			}
		};
		const literal = (m, value) => literals.push({ span: span(m.start, m.end), value: wellFormed(value) });
		// a declaration of a variable, a function or a class with `declare` is ambient, with its decorators;
		// a class field with `declare` and an enum are not (sec-typescript-early-errors)
		const declares = (m) => m.declare && /^(Variable|Class|Function)Declaration$|^TSDeclareFunction$/.test(m.type);
		const visitNode = (m, inherited) => {
			const ambient = inherited || !!declares(m);
			const k = `${m.start}:${m.end}`;
			if (typeof m.start === 'number' && !seen.has(k)) {
				seen.add(k);
				out.nodeSpans.push(span(m.start, m.end));
				const cs = [];
				for (const n of stack) for (const c of leadMap.get(n.start) ?? []) if (!cs.includes(c.value)) cs.push(c.value);
				if (cs.length) out.ignores.push({ span: span(m.start, m.end), comments: cs });
			}
			if (m.type === 'TSEnumDeclaration') add(m, 'enum_', ambient);
			if (m.type === 'TSParameterProperty') add(m, 'parameterProperty', ambient);
			if (m.type === 'AccessorProperty' || (m.type === 'PropertyDefinition' && m.accessor)) add(m, 'accessor', ambient);
			for (const d of m.decorators ?? []) add(d, 'decorator', ambient);
			if (m.type === 'TSModuleDeclaration') {
				const declare = !!(m.declare || m.kind === 'global' || m.global);
				add(m, { namespace: { declare, members: nsMembers(m, span) } }, ambient);
				visit(m.body, ambient || declare);
				return;
			}
			if (m.type === 'Literal' && typeof m.value === 'string') literal(m, m.value);
			if (m.type === 'TemplateElement' && typeof m.value?.cooked === 'string') literal(m, m.value.cooked);
			for (const k of Object.keys(m)) {
				if (k === 'decorators' || k === 'loc' || k === 'metadata' || k === 'leadingComments' || k === 'trailingComments') continue;
				const v = m[k];
				if (v && typeof v === 'object') visit(v, ambient);
			}
		};
		visit(u.nodes, false);
		if (literals.length) out.codes.strings.push({ ...ukey, literals });
		if (constructs.length) out.codes.ts.push({ ...ukey, constructs });
	}
	// the JavaScript `svelte-ignore` comments, with the fragment of the node they precede
	const commentEntries = new Map();
	for (const [pos, cs] of leadMap) {
		const u = starts.get(pos);
		if (!u) continue;
		const ignore = cs.filter((c) => /^\s*svelte-ignore\s/.test(c.value));
		if (!ignore.length) continue;
		const k = `${u.kind}:${u.start}`;
		if (!commentEntries.has(k)) commentEntries.set(k, { kind: u.kind, span: span(u.start, u.end), comments: [] });
		for (const c of ignore) commentEntries.get(k).comments.push({ data: c.value, span: span(c.start, c.end) });
	}
	out.codes.comments.push(...commentEntries.values());
	return out;
}

/** The classes of the statements of the body of a namespace or module declaration (`TsMember`). */
function nsMembers(m, span) {
	const b = m.body;
	if (!b) return [];
	if (b.type === 'TSModuleDeclaration') return [b.declare ? 'declared' : { namespace: { span: span(b.start, b.end) } }];
	if (!Array.isArray(b.body)) return [];
	return b.body.map((s) => {
		const d = s.type === 'ExportNamedDeclaration' && s.declaration ? s.declaration : s;
		if (d.type === 'TSInterfaceDeclaration' || d.type === 'TSTypeAliasDeclaration') return 'typeDecl';
		if (d.declare) return 'declared';
		if (d.type === 'TSModuleDeclaration') return { namespace: { span: span(d.start, d.end) } };
		return 'other';
	});
}

/** The shapes of the initializers of the const tags of a component (JSON of `SvelteCore.Component`)
 * from their own text, with parentheses kept (acorn `preserveParens`): a parenthesized expression or
 * a sequence expression; and the shape of the parenthesized expression of a debug tag. The reference parser rejects `{@const a = 1, b = 2}` before there is a tree,
 * and the re-keyed answers of convert.js do not distinguish `(a, b)` from `a, b`. */
export function constInitShapes(component) {
	const out = [];
	const visit = (v) => {
		if (Array.isArray(v)) return v.forEach(visit);
		if (!v || typeof v !== 'object') return;
		// the expression of a debug tag (debug.invalid-arguments): the parenthesized expressions, the
		// sequence expressions and the identifiers of its top (`{@debug (x)}`, `{@debug a, (b)}`)
		const dbg = v.debugTag?.t?.expr;
		if (dbg && typeof dbg.text === 'string') {
			let e;
			try {
				e = acorn.parseExpressionAt(dbg.text, 0, { ecmaVersion: 'latest', preserveParens: true });
			} catch {
				e = null;
			}
			if (e && dbg.text.slice(e.end).trim() === '') {
				const cp = cpMap(dbg.text);
				const js = (n) => ({ kind: 'expression', span: { start: dbg.span.start + cp[n.start], stop: dbg.span.start + cp[n.end] }, text: dbg.text.slice(n.start, n.end) });
				const push = (n, shape) => out.push({ kind: 'expression', span: n === e ? dbg.span : js(n).span, shape, declarations: [], references: [], topLevelAwait: false, topLevel: [] });
				const top = (n) => {
					if (n.type === 'ParenthesizedExpression') {
						push(n, { paren: { expr: js(n.expression) } });
						top(n.expression);
					} else if (n.type === 'SequenceExpression') {
						push(n, { sequence: { operands: n.expressions.map(js) } });
						n.expressions.forEach(top);
					} else if (n.type === 'Identifier') push(n, { identifier: { name: n.name } });
				};
				top(e);
			}
		}
		if (v.constTag) {
			const init = v.constTag.t.init;
			let e;
			try {
				e = acorn.parseExpressionAt(init.text, 0, { ecmaVersion: 'latest', preserveParens: true });
			} catch {
				e = null;
			}
			if (e && init.text.slice(e.end).trim() === '') {
				const cp = cpMap(init.text);
				const js = (n) => ({ kind: 'expression', span: { start: init.span.start + cp[n.start], stop: init.span.start + cp[n.end] }, text: init.text.slice(n.start, n.end) });
				let shape = null;
				if (e.type === 'ParenthesizedExpression') shape = { paren: { expr: js(e.expression) } };
				else if (e.type === 'SequenceExpression') shape = { sequence: { operands: e.expressions.map(js) } };
				if (shape) out.push({ kind: 'expression', span: init.span, shape, declarations: [], references: [], topLevelAwait: false, topLevel: [] });
			}
		}
		Object.values(v).forEach(visit);
	};
	visit(component);
	return out;
}

/** The deep shapes of the expressions of the attributes of `<svelte:options>` of a component (JSON
 * of `SvelteCore.Component`), from their own text (the reference parser rejects many invalid
 * `customElement` values before there is a tree). The expressions of a TypeScript component that are no
 * JavaScript are parsed as TypeScript: a type assertion in one is a `tsWrapper`. */
export function optionsShapes(component) {
	const out = [];
	for (const f of jsFragments(component.options ?? [])) {
		if (f.kind !== 'expression') continue;
		let e;
		try {
			e = acorn.parseExpressionAt(f.text, 0, { ecmaVersion: 'latest' });
		} catch {}
		if (component.ts && (!e || f.text.slice(e.end).trim() !== '')) {
			try {
				e = TSParser.parseExpressionAt(f.text, 0, { ecmaVersion: 'latest', sourceType: 'module', locations: true });
			} catch {}
		}
		if (!e) continue;
		if (f.text.slice(e.end).trim() !== '') continue;
		const cp = cpMap(f.text);
		deepShapes(e, (a, b) => ({ start: f.span.start + cp[a], stop: f.span.start + cp[b] }), f.text, out);
	}
	return out;
}

const TS_WRAPPERS = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression']);

/** The shapes of an expression and of all its nested object literals and literals, as `FragmentEntry`s. */
function deepShapes(e, span, source, out) {
	const js = (n) => ({ kind: 'expression', span: span(n.start, n.end), text: source.slice(n.start, n.end) });
	const lit = (n) => {
		if (n.regex) return { regexp: { text: n.raw } };
		if (n.bigint !== undefined) return { bigint: { text: n.raw } };
		if (typeof n.value === 'string') return { string: { value: n.value } };
		if (typeof n.value === 'number') return { number: { text: n.raw } };
		if (typeof n.value === 'boolean') return { boolean: { value: n.value } };
		if (n.value === null) return 'null';
		return null;
	};
	/** The callee of a call. An optional chain in parentheses, `(f?.call)()`, is the fragment with the
	 *  parentheses, because a ChainExpression has the span of its expression (below). */
	const callee = (n) => {
		const open = n.type === 'ChainExpression' && /\(\s*$/.exec(source.slice(0, n.start));
		const close = open && /^\s*\)/.exec(source.slice(n.end));
		if (!close) return reg(n);
		const chain = { start: open.index, end: n.end + close[0].length };
		out.push({ kind: 'expression', span: span(chain.start, chain.end), shape: { optionalChain: { expr: reg(n.expression) } }, declarations: [], references: [], topLevelAwait: false, topLevel: [] });
		return js(chain);
	};
	const reg = (n) => {
		let shape = { other: null };
		if (TS_WRAPPERS.has(n.type)) shape = { tsWrapper: { expr: reg(n.expression) } };
		else if (n.type === 'Literal' && lit(n)) shape = { literal: { lit: lit(n) } };
		else if (n.type === 'Identifier') shape = { identifier: { name: n.name } };
		else if (n.type === 'ArrowFunctionExpression' || n.type === 'FunctionExpression') shape = { function: { arrow: n.type === 'ArrowFunctionExpression', async: !!n.async } };
		else if (n.type === 'ObjectExpression')
			shape = {
				object: {
					properties: n.properties.map((p) => {
						if (p.type === 'SpreadElement') return { form: 'spread', key: { name: { name: '' } }, value: reg(p.argument) };
						const key = p.computed ? { computed: { expr: reg(p.key) } } : p.key.type === 'Identifier' ? { name: { name: p.key.name } } : p.key.type === 'Literal' && lit(p.key) ? { literal: { lit: lit(p.key) } } : { computed: { expr: reg(p.key) } };
						const form = p.kind === 'get' ? 'getter' : p.kind === 'set' ? 'setter' : p.method ? 'method' : p.shorthand ? 'shorthand' : 'init';
						return { form, key, value: reg(p.value) };
					})
				}
			};
		else if (n.type === 'ArrayExpression') shape = { array: { elements: n.elements.map((x) => (x ? reg(x) : null)) } };
		else if (n.type === 'MemberExpression') {
			const property = n.computed ? (n.property.type === 'Literal' && lit(n.property) ? { literal: { lit: lit(n.property) } } : { computed: { expr: reg(n.property) } }) : n.property.type === 'PrivateIdentifier' ? { privateName: { name: n.property.name } } : { name: { name: n.property.name } };
			shape = { member: { object: reg(n.object), property, optional: !!n.optional } };
		} else if (n.type === 'CallExpression') shape = { call: { callee: callee(n.callee), args: n.arguments.map(reg), optional: !!n.optional } };
		else if (n.type === 'SpreadElement') shape = { spread: { arg: reg(n.argument) } };
		else if (n.type === 'ChainExpression') {
			// a ChainExpression has the span of its expression: the entry of that span is the shape of
			// the outermost operation of the chain (a call, or a member access)
			return reg(n.expression);
		}
		out.push({ kind: 'expression', span: span(n.start, n.end), shape, declarations: [], references: [], topLevelAwait: false, topLevel: [] });
		return js(n);
	};
	reg(e);
}

/** The compile options with the options the harness sets (tests/harness/compile.js). */
function withHarness(co, filename) {
	return { ...co, filename, generate: 'client', dev: false };
}

/** @type {WeakMap<Function, { value: unknown } | { error: unknown }>} */
const called = new WeakMap();

/**
 * The result of a function of the compile options for `{ filename }`. It is called once, as in a
 * compilation (options.compile.custom-renderer-function): several passes of the checks ask for it.
 */
export function callOption(f, filename) {
	let r = called.get(f);
	if (!r) {
		try {
			r = { value: f({ filename }) };
		} catch (error) {
			r = { error };
		}
		called.set(f, r);
	}
	if ('error' in r) throw r.error;
	return r.value;
}

/** A JavaScript value as an `OptValue`; a function is called with `{ filename }`. */
export function optValue(v, filename, depth = 0) {
	if (v === undefined) return 'undefined';
	if (v === null) return 'null';
	if (typeof v === 'boolean') return { bool: { b: v } };
	if (typeof v === 'number') return { number: { text: String(v) } };
	if (typeof v === 'string') return { string: { s: v } };
	if (Array.isArray(v)) return 'array';
	if (typeof v === 'function') {
		let r;
		try {
			r = callOption(v, filename);
		} catch {
			r = undefined;
		}
		return { function: { result: depth < 6 ? optValue(r, filename, depth + 1) : 'other' } };
	}
	if (typeof v === 'object') {
		const props = [];
		for (const k in v) props.push({ key: k, value: optValue(v[k], filename, depth + 1) });
		return { object: { props } };
	}
	return 'other';
}

/** The warning codes for which the `warningFilter` option returns a falsy value. */
function filteredCodes(co, codes, filename) {
	if (typeof co.warningFilter !== 'function') return [];
	return codes.filter((code) => {
		try {
			return !co.warningFilter({ code, message: '', filename });
		} catch {
			return false;
		}
	});
}

/** The compile warning codes of Annex C (spec/92-annex-c-diagnostics). */
export function warningCodes(root) {
	const t = fs.readFileSync(path.join(root, 'spec/92-annex-c-diagnostics/02-catalogue.md'), 'utf8').split('\n');
	let on = false;
	const out = [];
	for (const l of t) {
		if (l.startsWith('## Compile warnings')) on = true;
		else if (l.startsWith('## ')) on = false;
		if (on && l.startsWith('| `')) out.push(l.match(/`([a-z0-9_]+)`/)[1]);
	}
	return out;
}

/** The decided codes of `check-codes`: the constructors of `Code` and of `XCode`. */
export function decidedCodes(leanDir) {
	const codes = new Set();
	for (const [file, head] of [['SvelteStatic/Diagnostic.lean', 'inductive Code where'], ['SvelteStatic/CodesBase.lean', 'inductive XCode where']]) {
		const src = fs.readFileSync(path.join(leanDir, file), 'utf8');
		const body = src.slice(src.indexOf(head), src.indexOf('deriving', src.indexOf(head)));
		for (const m of body.matchAll(/\|\s*([a-z][a-z0-9_]*)/g)) codes.add(m[1]);
	}
	return codes;
}

/** Re-key entries of the oracle tables to the fragments of a component: an entry whose kind and
 * span no fragment has takes the span of the smallest fragment of the same kind that contains it
 * with only white space, parentheses and comments outside. */
function rekeyEntries(entries, frags) {
	const bare = (t) => t.replace(/\/\*[\s\S]*?\*\//g, ' ').replace(/\/\/[^\n]*/g, ' ');
	return entries.map((e) => {
		if (frags.some((f) => f.kind === e.kind && f.span.start === e.span.start && f.span.stop === e.span.stop)) return e;
		const outer = frags
			.filter((f) => f.kind === e.kind && f.span.start <= e.span.start && e.span.stop <= f.span.stop)
			.filter((f) => {
				const a = [...f.text];
				const pre = a.slice(0, e.span.start - f.span.start).join('');
				const post = a.slice(e.span.stop - f.span.start).join('');
				return /^[\s(]*$/.test(bare(pre)) && /^[\s)]*$/.test(bare(post));
			})
			.sort((x, y) => x.span.stop - x.span.start - (y.span.stop - y.span.start))[0];
		return outer ? { ...e, span: outer.span } : e;
	});
}

/** The JavaScript fragments (`SvelteCore.Js`) of a JSON value. */
function jsFragments(v, out = []) {
	if (Array.isArray(v)) v.forEach((x) => jsFragments(x, out));
	else if (v && typeof v === 'object') {
		if (typeof v.kind === 'string' && v.span && typeof v.text === 'string') out.push(v);
		else Object.values(v).forEach((x) => jsFragments(x, out));
	}
	return out;
}

/** The input of `check-codes` for one row of the differential test. */
export function codesInput(input, source, co, { filename, warnings }) {
	const x = codesExtras(source, { filename, compileOptions: co, warningCodes: warnings });
	const component = structuredClone(input.component);
	if (x.sheet && component.styles?.length) component.styles[0].sheet = x.sheet;
	const frags = jsFragments(component);
	const codes = {
		rests: rekeyEntries(x.codes.rests, frags),
		params: rekeyEntries(x.codes.params, frags),
		ts: rekeyEntries(x.codes.ts, frags),
		strings: rekeyEntries(x.codes.strings, frags),
		comments: rekeyEntries(x.codes.comments, frags)
	};
	// the deeper shapes replace the shapes of the entries of the same fragments (their declarations
	// and references are kept); a fragment without an entry gets a new one
	const fragments = input.syntax.fragments.map((f) => ({ ...f }));
	const index = new Map(fragments.map((f, i) => [`${f.kind}:${f.span.start}:${f.span.stop}`, i]));
	for (const e of [...constInitShapes(component), ...optionsShapes(component), ...x.shapes]) {
		const k = `${e.kind}:${e.span.start}:${e.span.stop}`;
		if (index.has(k)) {
			const f = fragments[index.get(k)];
			if (!f.shapeOverridden) fragments[index.get(k)] = { ...f, shape: e.shape, shapeOverridden: true };
		} else {
			index.set(k, fragments.length);
			fragments.push({ ...e, shapeOverridden: true });
		}
	}
	const syntax = { ...input.syntax, fragments: fragments.map(({ shapeOverridden, ...f }) => f) };
	// the comments that precede each node (`JsStatic.ignores`): those of codesExtras, which leaves out
	// trailing comments (markup.ignore.script-trailing), replace those of convert.js for the nodes it has
	const mine = new Set(x.nodeSpans.map((sp) => `${sp.start}:${sp.stop}`));
	const ignores = [...x.ignores, ...(input.static.ignores ?? []).filter((e) => !mine.has(`${e.span.start}:${e.span.stop}`))];
	return { ...input, component, syntax, static: { ...input.static, ignores }, codes, compileOptions: x.compileOptions, filtered: x.filtered };
}

/** Whether `svelte-model` provides `check-codes`. */
export function hasCodes(exe) {
	try {
		return JSON.parse(execFileSync(exe, ['commands'], { encoding: 'utf8' })).some((c) => c.name === 'check-codes' && c.implemented);
	} catch {
		return false;
	}
}

/** Compare the diagnostics of the model with the expectations of a test (the rules of the main pass). */
function compare(r, o, C) {
	const errs = o.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code);
	const warns = o.diagnostics.filter((d) => d.severity === 'warning').map((d) => d.code).filter((c) => C.has(c));
	if (r.kind === 'compile-error') {
		const e = r.expectedError;
		if (C.has(e)) return errs.includes(e) ? { ok: true, why: 'compile-error, decided code: reported (agree)', extra: errs.filter((c) => c !== e) } : { ok: false, why: 'expected error not reported', expected: e, model: errs };
		return errs.length ? { ok: false, why: 'other decided error', expected: e, model: errs } : { ok: true, why: 'compile-error, undecided code: model reports no error (consistent)' };
	}
	if (errs.length) return { ok: false, why: 'model rejects an accepted component', model: errs };
	if (r.kind === 'compile' && r.expectedWarnings === undefined) return { ok: true, why: 'compile (no warning list): model accepts (agree)' };
	const expW = (r.expectedWarnings ?? []).filter((w) => C.has(w));
	const a = [...expW].sort().join(',');
	const b = [...warns].sort().join(',');
	if (a === b) return { ok: true, why: `${r.kind}: decided warnings agree` };
	return { ok: false, why: 'warnings differ', expected: expW, model: warns };
}

/**
 * The pass of `check-codes` over the rows of the main pass (`rows`, with the Lean abstract syntax)
 * and over the single-file tests that the main pass leaves out because of their compile options
 * (converted with tools/lean-check/convert.js).
 */
export async function codesPass(rows, { exe, leanDir, suite, root, verbose = false, filter, skip = () => false } = {}) {
	const C = decidedCodes(leanDir);
	const warnings = warningCodes(root);
	const items = [];
	/** The components of `skip`: another pass decides them, and a difference here is only listed. */
	const skipped = [];
	const superseded = [];
	for (const r of rows) items.push({ r, input: codesInput(r.input, r.source, r.co ?? {}, { filename: path.join(suite, r.rel, 'main.svelte'), warnings }) });
	// the tests left out of the main pass because of their compile options
	const extra = { added: 0, unparsed: 0 };
	const dirs = [];
	const walkDir = (d) => {
		for (const e of fs.readdirSync(d, { withFileTypes: true })) {
			const p = path.join(d, e.name);
			if (e.isDirectory()) walkDir(p);
			else if (e.name === 'test.js') dirs.push(path.dirname(p));
		}
	};
	walkDir(suite);
	const inRows = new Set(rows.map((r) => r.rel));
	for (const dir of dirs.sort()) {
		const rel = path.relative(suite, dir);
		if (inRows.has(rel) || (filter && !rel.includes(filter))) continue;
		const src = fs.readFileSync(path.join(dir, 'test.js'), 'utf8');
		const kind = /kind:\s*['"](compile-error|compile-warning|compile)['"]/.exec(src)?.[1];
		if (!kind) continue;
		const files = fs.readdirSync(dir, { recursive: true }).map(String).filter((f) => f !== 'test.js');
		if (files.length !== 1 || files[0] !== 'main.svelte') continue;
		const t = (await import(pathToFileURL(path.join(dir, 'test.js')))).default;
		if (t.level === 'reference' || !t.compileOptions) continue;
		const source = fs.readFileSync(path.join(dir, 'main.svelte'), 'utf8');
		const r = { rel, kind, expectedError: t.error?.code, expectedWarnings: t.warnings, source, co: t.compileOptions, extra: true };
		let input;
		try {
			input = convert(source, {});
		} catch {
			extra.unparsed++;
			continue;
		}
		extra.added++;
		items.push({ r, input: codesInput(input, source, t.compileOptions, { filename: path.join(dir, 'main.svelte'), warnings }) });
	}
	const res = spawnSync(exe, ['check-codes'], { cwd: leanDir, input: JSON.stringify(items.map((i) => i.input)), maxBuffer: 1 << 30, encoding: 'utf8' });
	if (res.status !== 0) {
		console.error('check-codes failed', res.stdout?.slice(0, 2000), res.stderr?.slice(0, 2000));
		return { disagreements: [{ why: 'check-codes failed' }] };
	}
	const outs = JSON.parse(res.stdout);
	const stats = {};
	const inc = (k) => (stats[k] = (stats[k] ?? 0) + 1);
	const disagreements = [];
	const perCode = {};
	const expected = new Set();
	items.forEach(({ r }, i) => {
		const o = outs[i];
		const other = skip(r.source);
		if (other) skipped.push(r);
		if (o.error) {
			inc('model input error');
			disagreements.push({ test: r.rel, why: 'model input error', detail: o.error });
			return;
		}
		if (r.kind === 'compile-error' && C.has(r.expectedError)) expected.add(r.expectedError);
		for (const w of r.expectedWarnings ?? []) if (C.has(w)) expected.add(w);
		const c = compare(r, o, C);
		if (!c.ok && other) {
			inc('differs, and check-ignores or check-attrs decides');
			superseded.push(r.rel);
			return;
		}
		const code = r.kind === 'compile-error' ? r.expectedError : null;
		if (code && C.has(code)) (perCode[code] ??= { agree: 0, disagree: 0 })[c.ok ? 'agree' : 'disagree']++;
		inc((r.extra ? '[compile options] ' : '') + (c.ok ? c.why : 'disagree: ' + c.why));
		if (!c.ok) disagreements.push({ test: r.rel, ...c, mode: o.mode });
	});
	console.log(`compile codes (svelte-model check-codes): ${C.size} decided codes; ${items.length} tests (${extra.added} added for their compile options, ${extra.unparsed} of those rejected by the reference parser and left out)`);
	for (const [k, v] of Object.entries(stats).sort()) console.log(`  ${k}: ${v}`);
	const agree = items.length - disagreements.length - superseded.length;
	console.log(`  agreement: ${agree} of ${items.length - superseded.length}`);
	if (superseded.length) console.log(`  differs, compared with check-ignores and check-attrs below: ${superseded.join(', ')}`);
	// the tests generated from the Lean models (90-formal-*) are not independent of the model
	const formal = items.filter(({ r }) => r.rel.startsWith('90-formal-'));
	const own = formal.filter(({ r }) => r.rel.startsWith('90-formal-static-codes'));
	console.log(`  of which generated from the Lean models (90-formal-*): ${formal.length} (${own.length} from 90-formal-static-codes); other tests: ${items.length - formal.length}, agreement ${items.length - formal.length - [...disagreements.map((d) => d.test), ...superseded].filter((t) => !t?.startsWith('90-formal-')).length}`);
	const untested = [...C].filter((c) => !expected.has(c)).sort();
	console.log(`  decided codes that no test of the pass expects: ${untested.length}${untested.length ? ' (' + untested.join(', ') + ')' : ''}`);
	if (verbose) {
		console.log('  per code:');
		for (const [k, v] of Object.entries(perCode).sort()) console.log(`    ${k}: ${v.agree} agree, ${v.disagree} disagree`);
	}
	if (verbose || disagreements.length <= 40) for (const d of disagreements) console.log('  ' + JSON.stringify(d));
	return { disagreements, stats, skipped };
}
