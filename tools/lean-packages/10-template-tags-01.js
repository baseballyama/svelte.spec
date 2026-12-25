#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-10-template-tags-01) for the syntax of the
 * template tags of chapter 10 from the Lean model of the syntax (formal/lean/SvelteSyntax,
 * Pkg10TemplateTags01*.lean, Annex D.4): html-tag.syntax, render.syntax, const.syntax, debug.syntax,
 * decl.syntax, decl.syntax.not-declaration, snippet.syntax and snippet.syntax.type-parameters.
 *
 * `svelte-model template-tags` matches the source text with the generated grammar. It reads
 * declaration tags and snippet signatures with the algorithms of
 * sec-externallexicaldeclaration and sec-externalsnippetparameters (theorems
 * `tagCore_accepted`, `tagCore_typeParameters_at` and `tagCore_annotation_at`). This script supplies what
 * the model takes as given: for [TS] of the source text and, for the second match, for [TS] true, the
 * results of the ECMAScript and TypeScript parsers for statements, type parameter lists and
 * parameter lists, the ranges of the type annotations (with the `?` of an optional parameter), and the answers of the other external nonterminals (tools/lean-syntax/front.js).
 *
 * The expected result of an accepted source text is its HTML, from `svelte-model render`
 * (`runtime`), or, for the tags and patterns that `render` does not evaluate, only that it is accepted (`compile`);
 * that of a near miss is the code of the syntax error. `render` runs the fragment from which the
 * model removed the types (theorem `typed_block`).
 *
 *   node tools/lean-packages/10-template-tags-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { externals, preprocess } from '../../grammar/externals.js';
import { JSParser, TSParser } from '../../grammar/reference.js';
import { astItem, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-10-template-tags-01');
const check = process.argv.includes('--check');

/** @param {string} command @param {any} input */
const model = (command, input) =>
	JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 26 }));

/**
 * The results of the parsers for one [TS], at every position of the source text where a signature or
 * a declaration can begin. The source texts of this script are ASCII, so that UTF-16 indices are
 * code point offsets.
 * @param {string} text the preprocessed source text
 * @param {boolean} ts
 */
function parserTable(text, ts) {
	/** @param {number} i */
	const parser = (i) => {
		const P = /** @type {any} */ (ts ? TSParser : JSParser);
		const p = new P({ sourceType: 'module', ecmaVersion: 16, locations: true }, text, i);
		p.nextToken();
		return p;
	};
	/** @type {Array<{ start: number, kind: string, pos: number | null }>} */
	const statements = [];
	/** @type {Array<[number, number]>} */
	const typeParameters = [];
	/** @type {Array<[number, number]>} */
	const parameters = [];
	/** @type {Array<[number, number]>} */
	const annotations = [];
	/** @param {any} node the ranges of the type annotations in the nodes of a parameter list */
	const annotate = (node) => {
		if (node === null || typeof node !== 'object') return;
		if (node.optional) {
			// the `?` of an optional parameter belongs to its type annotation
			const mark = node.type === 'Identifier' ? /^\s*\?/.exec(text.slice(node.start + node.name.length)) : null;
			if (mark === null) throw new Error('an optional parameter that is not a name is not in the table');
			const end = node.start + node.name.length + mark[0].length;
			annotations.push([end - 1, end]);
		}
		if (node.type === 'TSTypeAnnotation') annotations.push([node.start, node.end]);
		else for (const [key, v] of Object.entries(node)) if (key !== 'loc') annotate(v);
	};
	const ctx = { source: text, ts, lfOnly: true, error: null };
	for (let i = 0; i < text.length; i++) {
		if (/^(?:let|const|type)\b/.test(text.slice(i))) {
			try {
				const s = parser(i).parseStatement(null, true, Object.create(null));
				if (s.type === 'VariableDeclaration') statements.push({ start: i, kind: 'declaration', pos: s.end });
				else statements.push({ start: i, kind: s.type === 'ExpressionStatement' ? 'expressionStatement' : 'other', pos: null });
			} catch (/** @type {any} */ e) {
				if (typeof e.pos !== 'number') throw e;
				statements.push({ start: i, kind: 'fails', pos: e.pos });
			}
		} else if (ts && text[i] === '<') {
			try {
				const p = parser(i);
				typeParameters.push([i, p.tsParseTypeParameters(p.tsParseConstModifier).end]);
			} catch (/** @type {any} */ e) {
				if (typeof e.pos !== 'number') throw e;
			}
		} else if (text[i] === '(') {
			// from `(`, the external nonterminal is the parameter list of the parser with its early errors
			const end = externals.SnippetParameters.match(ctx, i);
			if (end < 0) continue;
			parameters.push([i + 1, end]);
			if (ts) {
				const node = {};
				parser(i).parseFunctionParams(node);
				annotate(/** @type {any} */ (node).params);
			}
		}
	}
	return { statements, typeParameters, parameters, annotations };
}

/** The input of `template-tags` for a source text. @param {string} source */
function tagItem(source) {
	if (/[^\0-\x7f]/.test(source)) throw new Error('the source texts of this script are ASCII');
	const { text, ts } = preprocess(source);
	const item = astItem(source);
	/** @param {any[]} table the answers without those that the model computes */
	const others = (table) => table.filter((e) => e.external !== 'snippetParameters' && e.external !== 'lexicalDeclaration');
	return {
		source,
		ts,
		externals: others(item.externals),
		...(item.externalsTs && { externalsTs: others(item.externalsTs) }),
		parser: parserTable(text, ts),
		parserTs: parserTable(text, true)
	};
}

const SCRIPT = `<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

`;
const VALUES = [['a', "'A'"], ['b', "'B'"], ['o', "{ p: 'P', q: ['Q', 'R'] }"], ['yes', 'true']];
const TS_SCRIPT = SCRIPT.replace('<script>', '<script lang="ts">');
const S = '{#snippet s(x, y)}<i>{x}{y}</i>{/snippet}';

/**
 * [name, requirement, description, markup, options]: `code` for a source text that the model must
 * reject, `compile` for tags and patterns that `render` does not evaluate, `script` for another script, `legacy` for legacy mode, where the early error
 * `block_unexpected_character` does not forbid white space after `{` (sec-white-space).
 * @type {Array<[string, string, string, string, { code?: string, compile?: boolean, script?: string, legacy?: boolean }?]>}
 */
const TESTS = [
	['html-plain', 'html-tag.syntax', 'An HTML tag is accepted', `<p>{@html a}</p>`],
	['html-white-space', 'html-tag.syntax', 'In legacy mode, white space is allowed at each _ of an HTML tag', `<p>{ @html\n\ta\t}</p>`, { legacy: true }],
	['html-expression', 'html-tag.syntax', 'The argument of an HTML tag is any expression', `<p>{@html yes ? a + b : b}</p>`],
	['html-parenthesized', 'html-tag.syntax', 'The argument of an HTML tag can begin with a parenthesis and contain braces', `<p>{@html ({ v: a }).v}</p>`],
	['html-no-space', 'html-tag.syntax', 'Near miss: @html without white space is not an HTML tag', `<p>{@html(a)}</p>`, { code: 'expected_whitespace' }],
	['html-no-argument', 'html-tag.syntax', 'Near miss: an HTML tag needs an expression', `<p>{@html }</p>`, { code: 'js_parse_error' }],
	['html-two-arguments', 'html-tag.syntax', 'Near miss: only one expression is matched', `<p>{@html a b}</p>`, { code: 'expected_token' }],

	['render-call', 'render.syntax', 'A render tag is accepted', `${S}{@render s(a, b)}`],
	['render-white-space', 'render.syntax', 'White space is allowed after @render and before the } of a render tag', `${S}{@render\n s(a, b) }`],
	['render-optional', 'render.syntax', 'An optional call is accepted', `${S}{@render s?.(a, b)}`],
	['render-no-arguments', 'render.syntax', 'A call without arguments is accepted', `{#snippet n()}<i>n</i>{/snippet}{@render n()}`],
	['render-member', 'render.syntax', 'Calls of members are accepted', `${S}{#if !yes}{@render o.f()}{@render o?.f()}{/if}`, { compile: true }],
	['render-callee', 'render.syntax', 'Calls of a parenthesized callee and of the result of a call are accepted', `${S}{#if !yes}{@render (yes ? s : o.f)()}{@render o.f()()}{/if}`, { compile: true }],
	['render-no-space', 'render.syntax', 'Near miss: @render without white space is not a render tag', `${S}{@render(s)()}`, { code: 'expected_whitespace' }],
	['render-unclosed', 'render.syntax', 'Near miss: a render tag ends with }', `${S}{@render s() a}`, { code: 'expected_token' }],

	['const-plain', 'const.syntax', 'A const tag is accepted', `{#if yes}{@const c = a}<p>{c}</p>{/if}`],
	['const-white-space', 'const.syntax', 'In legacy mode, white space is optional around = and allowed at the ends of a const tag', `{#if yes}{ @const\tc=a\n}<p>{c}</p>{/if}`, { legacy: true }],
	['const-object', 'const.syntax', 'An object pattern is accepted', `{#if yes}{@const { p, q: [r, ...t] } = o}<p>{p}{r}{t[0]}</p>{/if}`, { compile: true }],
	['const-object-value', 'const.syntax', 'An object pattern binds its names', `{#if yes}{@const { p } = o}<p>{p}</p>{/if}`],
	['const-array', 'const.syntax', 'An array pattern with a default value is accepted', `{#if yes}{@const [c, , d = b] = [a]}<p>{c}{d}</p>{/if}`, { compile: true }],
	['const-sequence', 'const.syntax', 'A parenthesized sequence expression is accepted as initializer', `{#if yes}{@const c = (a, b)}<p>{c}</p>{/if}`, { compile: true }],
	['const-no-initializer', 'const.syntax', 'Near miss: a const tag needs an initializer', `{#if yes}{@const c}{/if}`, { code: 'expected_token' }],
	['const-no-space', 'const.syntax', 'Near miss: @const without white space is not a const tag', `{#if yes}{@const{ p } = o}{/if}`, { code: 'expected_whitespace' }],
	['const-reserved', 'const.syntax', 'Near miss: a reserved word is not a pattern', `{#if yes}{@const new = a}{/if}`, { code: 'unexpected_reserved_word' }],

	['debug-empty', 'debug.syntax', 'A debug tag without arguments is accepted', `{@debug}`, { compile: true }],
	['debug-one', 'debug.syntax', 'A debug tag with one argument is accepted', `{@debug a}`, { compile: true }],
	['debug-three', 'debug.syntax', 'A debug tag with three arguments is accepted', `{@debug a, b , o }`, { compile: true }],
	['debug-empty-white-space', 'debug.syntax', 'White space is allowed in a debug tag without arguments', `{@debug\n}`, { compile: true }],
	['debug-trailing-comma', 'debug.syntax', 'Near miss: the arguments of a debug tag are an expression, without a trailing comma', `{@debug a,}`, { code: 'js_parse_error' }],
	['debug-unclosed', 'debug.syntax', 'Near miss: a debug tag ends with }', `{@debug a b}`, { code: 'expected_token' }],

	['decl-let', 'decl.syntax', 'A let declaration tag is accepted', `{let c = a}<p>{c}</p>`, { compile: true }],
	['decl-const', 'decl.syntax', 'A const declaration tag is accepted', `{const c = a}<p>{c}</p>`, { compile: true }],
	['decl-white-space', 'decl.syntax', 'White space is allowed at the ends of a declaration tag', `{\n\tconst c = a\n}<p>{c}</p>`, { compile: true }],
	['decl-no-initializer', 'decl.syntax', 'A let declaration without an initializer is accepted', `{let c}<p>{c}</p>`, { compile: true }],
	['decl-list', 'decl.syntax', 'Several declarators and patterns are accepted', `{const { p } = o, [q] = o.q, r = p + q}<p>{r}</p>`, { compile: true }],
	['decl-const-no-initializer', 'decl.syntax', 'Near miss: a const declaration needs an initializer', `{const c}`, { code: 'js_parse_error' }],
	['decl-two-statements', 'decl.syntax', 'Near miss: a declaration tag has one declaration', `{let c = a; let d = b}`, { code: 'expected_token' }],

	['not-decl-letter', 'decl.syntax.not-declaration', 'letter does not start with the word let', `<p>{letter}{constant}{typed}</p>`, { script: `<script>\n\tlet letter = 'l';\n\tlet constant = 'c';\n\tlet typed = 't';\n</script>\n\n` }],
	['not-decl-type', 'decl.syntax.not-declaration', 'type is an expression statement', `<p>{type}{ type }{type + 1}</p>`, { script: `<script>\n\tlet type = 't';\n</script>\n\n` }],
	['not-decl-type-ts', 'decl.syntax.not-declaration', 'type is an expression statement when [TS] is true', `<p>{type}{type + 1}</p>`, { script: `<script lang="ts">\n\tlet type = 't';\n</script>\n\n` }],
	['not-decl-type-assignment', 'decl.syntax.not-declaration', 'type = 1 is an expression statement', `<p>{type = 1}</p>`, { compile: true, script: `<script>\n\tlet type = 't';\n</script>\n\n` }],
	['not-decl-type-call', 'decl.syntax.not-declaration', 'Calls and members of type are expression statements', `<p>{type.p}{type.q[0]}</p>`, { script: `<script>\n\tlet type = { p: 'P', q: ['Q', 'R'] };\n</script>\n\n` }],

	['snippet-plain', 'snippet.syntax', 'A snippet block is accepted', `{#snippet f(x)}<b>{x}</b>{/snippet}{@render f(a)}`],
	['snippet-default', 'snippet.syntax', 'A parameter with a default value is accepted', `{#snippet f(x, y = 'd')}<b>{x}{y}</b>{/snippet}{@render f(a)}`],
	['snippet-pattern', 'snippet.syntax', 'Destructuring patterns are accepted as parameters', `{#snippet f({ p, q: [r] }, [x = 'd'])}<b>{p}{r}{x}</b>{/snippet}{@render f(o, [])}`],
	['snippet-trailing-comma', 'snippet.syntax', 'A trailing comma is accepted', `{#snippet f(x, y,)}<b>{x}{y}</b>{/snippet}{@render f(a, b)}`],
	['snippet-white-space', 'snippet.syntax', 'In legacy mode, white space is accepted at each _ of a snippet block, also before and after the parameter list', `{ #snippet\tf \n( x )\n }<b>{x}</b>{ /snippet }{@render f(a)}`, { legacy: true }],
	['snippet-wrong-close', 'snippet.syntax', 'Near miss: a snippet block is closed by /snippet', `{#snippet f(x)}{x}{/if}`, { code: 'expected_token' }],
	['snippet-unclosed-tag', 'snippet.syntax', 'Near miss: the opening tag ends after the parameter list', `{#snippet f(x) y}{x}{/snippet}`, { code: 'expected_token' }],

	['types-parameters', 'snippet.syntax.type-parameters', 'With [TS] true, type parameters are accepted and have no effect', `{#snippet f<T>(x)}<b>{x}</b>{/snippet}{@render f(a)}`, { script: TS_SCRIPT }],
	['types-annotations', 'snippet.syntax.type-parameters', 'With [TS] true, parameter type annotations are accepted and have no effect', `{#snippet f(x: string, y: { z: number } | null = null)}<b>{x}{y}</b>{/snippet}{@render f(a, b)}`, { script: TS_SCRIPT }],
	['types-both', 'snippet.syntax.type-parameters', 'With [TS] true, constrained type parameters and annotations that use them are accepted and have no effect', `{#snippet f<T extends string, U = Array<T>>(x: T, y: U)}<b>{x}{y}</b>{/snippet}{@render f(a, b)}`, { script: TS_SCRIPT }],
	['types-optional', 'snippet.syntax.type-parameters', 'With [TS] true, an optional parameter with a type annotation is accepted, and its ? has no effect', `{#snippet f(x: string, y ?: string)}<b>{x}{y ?? 'none'}</b>{/snippet}{@render f(a)}`, { script: TS_SCRIPT }],
	['types-arrow', 'snippet.syntax.type-parameters', 'With [TS] true, type parameters and annotations with function types and parentheses are accepted and have no effect', `{#snippet f <T extends (v: string) => void> (x: string, { p, q }: { p: string, q: Array<string> }, g: T | null = null)}<b>{x}{p}</b>{/snippet}{@render f(a, o)}`, { script: TS_SCRIPT }],
	['types-nested', 'snippet.syntax.type-parameters', 'With [TS] true, type parameters and annotations are accepted in a snippet block inside other markup', `{#if yes}<p>{#snippet f<T>(x: T)}<b>{x}</b>{/snippet}{@render f(a)}</p>{/if}`, { script: TS_SCRIPT }],
	['types-invalid', 'snippet.syntax.type-parameters', 'Near miss: with [TS] true, the text between the angle brackets is type parameters', `{#snippet f<T U>(x)}{x}{/snippet}`, { script: TS_SCRIPT, code: 'js_parse_error' }],
	['js-type-parameters', 'snippet.syntax.type-parameters', 'With [TS] false, type parameters are rejected with expected_token', `{#snippet f<T>(x)}{x}{/snippet}`, { code: 'expected_token' }],
	['js-type-parameters-first', 'snippet.syntax.type-parameters', 'With [TS] false, type parameters are rejected in a component that begins with the snippet block', `{#snippet f<T>(x)}{x}{/snippet}`, { script: '', code: 'expected_token' }],
	['js-type-parameters-nested', 'snippet.syntax.type-parameters', 'With [TS] false, type parameters are rejected with expected_token in a snippet block inside other markup', `{#if yes}<p>{#snippet f<T>(x)}{x}{/snippet}</p>{/if}`, { code: 'expected_token' }],
	['js-type-parameters-later', 'snippet.syntax.type-parameters', 'With [TS] false, type parameters are rejected with expected_token after other markup', `<p title="t">{a}</p>{#each o.q as v}{v}{/each}{#snippet f<T>(x)}{x}{/snippet}`, { code: 'expected_token' }],
	['js-type-parameters-annotation', 'snippet.syntax.type-parameters', 'With [TS] false, type parameters with an annotation that uses them are rejected with js_parse_error', `{#snippet f<T>(x: T)}{x}{/snippet}`, { script: '', code: 'js_parse_error' }],
	['js-type-parameters-as', 'snippet.syntax.type-parameters', 'With [TS] false, type parameters in a component with an as expression elsewhere are rejected with js_parse_error', `{#snippet f<T>(x)}{x}{/snippet}{x as any}`, { script: '', code: 'js_parse_error' }],
	['js-annotation', 'snippet.syntax.type-parameters', 'With [TS] false, a parameter type annotation is rejected with js_parse_error', `{#snippet f(x: string)}{x}{/snippet}`, { script: '', code: 'js_parse_error' }],
	['js-annotation-script', 'snippet.syntax.type-parameters', 'With [TS] false, a parameter type annotation is rejected after a script', `{#snippet f(x: string)}{x}{/snippet}`, { code: 'js_parse_error' }],
	['js-annotation-nested', 'snippet.syntax.type-parameters', 'With [TS] false, a parameter type annotation is rejected with js_parse_error in a snippet block inside other markup', `{#if yes}<p>{#snippet f(x: string)}{x}{/snippet}</p>{/if}`, { code: 'js_parse_error' }]
];

/**
 * The fragment of `template-tags` as `render` reads it: the parameters of a snippet are the text between
 * the parentheses.
 * @param {any} value
 * @returns {any}
 */
function forRender(value) {
	if (Array.isArray(value)) return value.map(forRender);
	if (value === null || typeof value !== 'object') return value;
	const out = Object.fromEntries(Object.entries(value).map(([k, v]) => [k, forRender(v)]));
	const text = out.snippetBlock?.b.parameters.text;
	if (text !== undefined) {
		if (!/^\(.*\)$/s.test(text)) throw new Error(`snippet parameters: ${text}`);
		out.snippetBlock.b.parameters.text = text.slice(1, -1);
	}
	return out;
}

const CASES = TESTS.map(([name, spec, description, markup, o = {}]) => {
	const script = o.script ?? SCRIPT;
	return { name, spec, description, ...o, source: `${script}${markup}\n` };
});
const outs = model('template-tags', { items: CASES.map((c) => tagItem(c.source)) });

const header = `// Generated by tools/lean-packages/10-template-tags-01.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg10TemplateTags01*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** The values of the variables of a script, one declaration a line. @param {string} source */
const values = (source) => Array.from(source.matchAll(/^\tlet (\w+) = (.*);$/gm), (m) => [m[1], m[2]]);
if (JSON.stringify(values(SCRIPT)) !== JSON.stringify(VALUES)) throw new Error('the values of the script');

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
/** @type {string[]} */
const problems = [];
for (const [i, c] of CASES.entries()) {
	const o = outs[i];
	// the case states the expected code; a model that gives another one stops the script
	if (o.error?.code !== c.code) {
		problems.push(`${c.name}: the model ${o.ok ? 'accepts' : `rejects (${o.error?.code})`} the source text, the case expects ${c.code ?? 'acceptance'}`);
		continue;
	}
	let expect;
	if (!o.ok) expect = `kind: 'compile-error',\n\tcompileOptions: { runes: ${!c.legacy} },\n\terror: { code: ${JSON.stringify(o.error.code)} }`;
	else if (c.compile) expect = `kind: 'compile',\n\tcompileOptions: { runes: ${!c.legacy} }`;
	else {
		const r = model('render', { main: 'Main', components: [{ name: 'Main', props: [], fragment: forRender(o.untyped) }], steps: [values(c.source)] });
		const html = r.steps?.[0]?.html;
		if (typeof html !== 'string') {
			problems.push(`${c.name}: ${JSON.stringify(r)}`);
			continue;
		}
		expect = `kind: 'runtime',\n\tcompileOptions: { runes: ${!c.legacy} },\n\thtml: ${JSON.stringify(html)}`;
	}
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`${header}
export default defineTest({
	spec: ${JSON.stringify([c.spec])},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	${expect}
});
`
	);
}

if (problems.length) throw new Error(problems.join('\n'));

/** @type {string[]} */
const existing = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => !e.isDirectory()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
let changed = 0;
for (const [f, text] of files) {
	const p = path.join(OUT, f);
	if (fs.existsSync(p) && fs.readFileSync(p, 'utf8') === text) continue;
	changed++;
	if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
	else {
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
}
for (const f of existing) {
	if (files.has(f)) continue;
	changed++;
	const p = path.join(OUT, f);
	if (check) console.error(`extra: ${path.relative(ROOT, p)}`);
	else {
		fs.rmSync(p);
		if (fs.readdirSync(path.dirname(p)).length === 0) fs.rmdirSync(path.dirname(p));
	}
}
console.log(`${CASES.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
