/**
 * The input of `svelte-model check-unified` and `check-module-unified` (formal/lean/SvelteStatic,
 * Unified.lean, UnifiedModule.lean; spec/93-annex-d-formal/05-static.md, sec-annex-d-static-unified).
 *
 * `sideTable(source)` computes the syntax facts that the trees `Es` (tools/lean-check/es.js) do not
 * record: the spans of the generator functions, the keys of the object literals and the spans of
 * the local names of default import specifiers. They are syntax only (ESTree of `svelte/compiler`
 * `parse` for a component, of acorn for a Svelte module); the rules are decided in Lean.
 *
 * `declarations(source, item)` is the answer of the declaration oracle of `ast-int`
 * (sec-externallexicaldeclaration steps 3 and 4), as tools/lean-syntax/diff-int.js computes it.
 */
import { parse } from 'svelte/compiler';
import { cpMap } from './es.js';
import { preprocess } from '../../grammar/externals.js';
import { JSParser, TSParser } from '../../grammar/reference.js';

const isNode = (n) => n && typeof n === 'object' && typeof n.type === 'string';

/** The side table of an ESTree (or of the modern AST of a component). */
function collect(root, cp) {
	const sp = (n) => ({ start: cp[n.start], stop: cp[n.end] });
	const generators = [];
	const objects = [];
	const defaultImports = [];
	const seen = new Set();
	const walk = (n) => {
		if (Array.isArray(n)) return n.forEach(walk);
		if (!n || typeof n !== 'object' || seen.has(n)) return;
		seen.add(n);
		if (isNode(n) && typeof n.start === 'number') {
			if ((n.type === 'FunctionDeclaration' || n.type === 'FunctionExpression') && n.generator) generators.push(sp(n));
			if (n.type === 'ObjectExpression') {
				// legacy.api.creation-warning: an identifier key, written as it is or as the computed
				// property name `[name]`; any other key (a literal, also computed, a spread) is `other`
				const keys = n.properties.map((p) =>
					p.type === 'Property' && p.key.type === 'Identifier' ? { ident: { n: p.key.name } } : 'other'
				);
				objects.push({ span: sp(n), keys });
			}
			if (n.type === 'ImportDefaultSpecifier') defaultImports.push(sp(n.local));
		}
		for (const k of Object.keys(n)) {
			if (k === 'parent' || k === '__parent' || k === 'metadata' || k === 'loc' || k === 'range') continue;
			walk(n[k]);
		}
	};
	walk(root);
	return { generators, objects, defaultImports, names: [] };
}

/**
 * The Unicode properties of the code points outside ASCII of the tag names of a source text
 * (IsComponentName, sec-iscomponentname): ID_Start, ID_Continue and General_Category Lu. Every
 * code point outside ASCII of the source text is listed, so that the answer does not depend on
 * how the tag names are found.
 */
export function nameCodePoints(source) {
	const seen = new Set();
	const out = [];
	for (const ch of source) {
		const c = ch.codePointAt(0);
		if (c < 128 || seen.has(c)) continue;
		seen.add(c);
		out.push({ code: c, idStart: /\p{ID_Start}/u.test(ch), idContinue: /\p{ID_Continue}/u.test(ch), upper: /\p{Lu}/u.test(ch) });
	}
	return out;
}

/** The side table of a component (from the reference parser), or empty if it rejects the source. */
export function sideTable(source) {
	try {
		return { ...collect(parse(source, { modern: true }), cpMap(source)), names: nameCodePoints(source) };
	} catch {
		return { generators: [], objects: [], defaultImports: [], names: nameCodePoints(source) };
	}
}

/**
 * The comments that precede a parenthesized node (markup.ignore.script: a JavaScript
 * `svelte-ignore` comment suppresses the warnings of the expression it precedes, parenthesized or
 * not), as entries of `JsStatic.ignores` for that node and every node inside it. The answers of
 * codes.js stop at a `(` after the comment; these entries complete them. Syntax only (the comments
 * and the ESTree nodes of the reference parser).
 */
export function parenIgnores(source) {
	let ast;
	try {
		ast = parse(source, { modern: true });
	} catch {
		return [];
	}
	const cp = cpMap(source);
	const comments = [...(ast.comments ?? [])].sort((a, b) => a.start - b.start);
	const byStart = new Map(comments.map((c) => [c.start, c]));
	const nodes = [];
	const seen = new Set();
	const walk = (n) => {
		if (Array.isArray(n)) return n.forEach(walk);
		if (!n || typeof n !== 'object' || seen.has(n)) return;
		seen.add(n);
		if (isNode(n) && typeof n.start === 'number' && typeof n.end === 'number') nodes.push(n);
		for (const k of Object.keys(n)) {
			if (k === 'parent' || k === '__parent' || k === 'metadata' || k === 'loc' || k === 'range') continue;
			walk(n[k]);
		}
	};
	walk(ast.fragment);
	walk(ast.instance);
	walk(ast.module);
	const starts = new Set(nodes.map((n) => n.start));
	const skip = (pos) => {
		for (;;) {
			while (pos < source.length && /\s/.test(source[pos])) pos++;
			const nx = byStart.get(pos);
			if (nx) pos = nx.end;
			else return pos;
		}
	};
	const out = new Map();
	for (const c of comments) {
		// the first node after the comment and one or more `(` (the outermost parenthesized node)
		let pos = skip(c.end);
		let parens = 0;
		while (source[pos] === '(' && !(parens > 0 && starts.has(pos))) {
			pos = skip(pos + 1);
			parens++;
		}
		if (parens === 0 || !starts.has(pos)) continue;
		const heads = nodes.filter((n) => n.start === pos);
		for (const h of heads)
			for (const n of nodes)
				if (n.start >= h.start && n.end <= h.end) {
					const k = `${cp[n.start]}:${cp[n.end]}`;
					if (!out.has(k)) out.set(k, { span: { start: cp[n.start], stop: cp[n.end] }, comments: [] });
					if (!out.get(k).comments.includes(c.value)) out.get(k).comments.push(c.value);
				}
	}
	return [...out.values()];
}

/** The side table of a Svelte module (from acorn). */
export async function moduleSideTable(source) {
	const acorn = await import('acorn');
	return collect(acorn.parse(source, { ecmaVersion: 'latest', sourceType: 'module' }), cpMap(source));
}

/**
 * The answers of the declaration oracle (sec-externallexicaldeclaration steps 3 and 4), as in
 * tools/lean-syntax/diff-int.js.
 */
export function declarations(source, item) {
	const pre = preprocess(source);
	const text = pre.text;
	const cpToU16 = [];
	for (let u = 0; u < text.length; u += text.codePointAt(u) > 0xffff ? 2 : 1) cpToU16.push(u);
	cpToU16.push(text.length);
	const u16ToCp = new Map(cpToU16.map((u, c) => [u, c]));
	const out = [];
	for (const e of item.externals) {
		if (e.external !== 'lexicalDeclaration' || e.stop !== null) continue;
		const start = cpToU16[e.start];
		const Parser = pre.ts ? TSParser : JSParser;
		let statement;
		try {
			const p = new Parser({ sourceType: 'module', ecmaVersion: 16, locations: true, onComment: () => {} }, text, start);
			p.nextToken();
			statement = p.parseStatement(null, true, Object.create(null));
		} catch (err) {
			const pos = typeof err?.pos === 'number' ? err.pos : start;
			out.push({ start: e.start, kind: 'parser', pos: u16ToCp.get(Math.min(pos, text.length)) ?? e.start });
			continue;
		}
		if (statement.type === 'ExpressionStatement') out.push({ start: e.start, kind: 'expressionStatement' });
		else if (!(statement.type === 'VariableDeclaration' && (statement.kind === 'let' || statement.kind === 'const')))
			out.push({ start: e.start, kind: 'otherStatement' });
	}
	return out;
}
