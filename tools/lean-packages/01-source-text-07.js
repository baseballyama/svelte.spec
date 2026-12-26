#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-01-source-text-07) for the source text of the
 * top-level `script` and `style` elements and of `<svelte:options>` (chapter 01, the work package
 * 01-source-text-07) from the Lean model of the syntax (formal/lean/SvelteSyntax/Pkg01SourceText07*.lean, Annex D.4).
 *
 * `svelte-model source-code` gives, for a source text, the code of its syntax error (`sourceCode`), or the
 * scripts, the styles and the template of the component (`Build.construct`). `code` and `is` of a case are what the
 * requirements of the case prescribe; the script fails if the model gives anything else.
 *
 * Before the tests are written, the model is compared with the reference on the cases and on the source texts of `TABLE`:
 * the code of the syntax error, or the spans, the attributes and the top-level nodes of the parsed component.
 *
 *   node tools/lean-packages/01-source-text-07.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { astItem, BIN } from '../lean-syntax/front.js';
import { selfClosing } from '../lean-check/unified-run.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-01-source-text-07';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

/** @typedef {{ name: string, spec: string[], what: string, source: string, code?: string, kind?: 'runtime' | 'compile' | 'compile-warning', is?: (c: any) => boolean }} Case */
/** @type {Case[]} */
const CASES = [];
/** @param {string} name @param {string[]} spec @param {string} code @param {string} what @param {string} source */
const bad = (name, spec, code, what, source) => CASES.push({ name, spec, code, what, source });
/** @param {string} name @param {string[]} spec @param {'runtime' | 'compile' | 'compile-warning'} kind @param {string} what @param {string} source @param {(c: any) => boolean} is */
const good = (name, spec, kind, what, source, is) => CASES.push({ name, spec, kind, what, source, is });

const EOF = 'unexpected_eof';
const TOKEN = 'expected_token';
const SCRIPT = 'source.script.';
const STYLE = 'source.style.';
const ATTR = 'source.static-attribute.';

// ---- the end of the source text in a start tag ---------------------------------------------------
bad('script-eof-name', [`${SCRIPT}eof`], EOF, 'The source text ends after `<script`, which follows other markup', '<p>a</p>\n<script');
bad('script-eof-quoted', [`${SCRIPT}eof`, `${ATTR}eof`], EOF, 'The source text ends after the closing quote of an attribute value', '<script module lang="ts"');
bad('script-eof-open-quote', [`${SCRIPT}eof`, `${ATTR}eof`], EOF, 'The source text ends in a quoted attribute value', '<script lang="ts');
bad('script-eof-after-tag', [`${SCRIPT}eof`], EOF, 'The source text ends right after the start tag', '<script lang="ts">');
bad('script-eof-white-space', [`${SCRIPT}eof`], EOF, 'Only white space, which is trimmed, follows the start tag', '<p>a</p>\n<script>\n\t ');
bad('script-eof-after-error', [`${ATTR}eof`], TOKEN, 'The quote is not closed, so the value is the unquoted text `"a`, and an `=` follows white space before the source text ends', '<script lang="a =');
bad('style-eof-name', [`${STYLE}eof`], EOF, 'The source text ends after `<style`', '<p>a</p>\n<style');
bad('style-eof-attribute', [`${STYLE}eof`, `${ATTR}eof`], EOF, 'The source text ends after an attribute name', '<style media="a" lang');

// ---- static attributes ---------------------------------------------------------------------------
const MISSING = 'expected_attribute_value';
bad('missing-value-script', [`${ATTR}missing-value`], MISSING, 'No value after `=` in the start tag of a script', '<script module lang=>let a = 1;</script>');
bad('missing-value-space', [`${ATTR}missing-value`], MISSING, 'White space and no value after `=` in the start tag of a style', '<style media=\n>p{color:red}</style>');
bad('missing-value-eof', [`${ATTR}missing-value`], MISSING, 'The source text ends after the `=`', '<script lang=');
bad('quote-after-name', [`${ATTR}quote`], TOKEN, 'A quote right after an attribute name', '<script lang"ts"></script>');
bad('quote-after-value', [`${ATTR}quote`], TOKEN, 'A quote of the other kind right after an attribute value', '<style media="a"\'></style>');
bad('space-before-equals-script', [`${ATTR}space-before-equals`], TOKEN, 'White space before the `=` in the start tag of a script', '<script lang ="ts">let a = 1;</script>');
bad('space-before-equals-style', [`${ATTR}space-before-equals`], TOKEN, 'A line break before the `=` in the start tag of a style', '<style a\n= b></style>');
bad('value-later-quote', [`${ATTR}value-quotes`], TOKEN, 'A later quote of the same kind, after the start tag, ends the value, and a name follows it', '<script context="module\'>let a = "x"</script>');
const value = (/** @type {any} */ s, /** @type {string} */ n) => s.attributes.find((/** @type {any} */ a) => a.name === n)?.value;
good('value-mismatched-quotes', [`${ATTR}value-quotes`], 'compile-warning', 'The value of `context="module\'` is `module`: the script is a module script, and another script is the instance script', '<script context="module\'>export const a = 1;</script>\n<script>let b = 1;</script>\n{b}', (c) => c.scripts.length === 2 && value(c.scripts[0], 'context') === 'module');
good('static-text', [`${SCRIPT}static-attributes`], 'runtime', 'Braces in the attribute values of a script are text: they need not hold an expression', '<script data-a={1+} data-b="{(}" data-c=\'{#if\'>const a = 1;</script>\n<p>{a}</p>', (c) => value(c.scripts[0], 'data-a') === '{1+}' && value(c.scripts[0], 'data-b') === '{(}' && value(c.scripts[0], 'data-c') === '{#if');

// ---- the content and the end tag of a script -----------------------------------------------------
bad('script-self-closing', [`${SCRIPT}self-closing`], TOKEN, 'A self-closing script', '<script module />\n<p>a</p>');
bad('script-self-closing-end-tag', [`${SCRIPT}self-closing`], TOKEN, 'A self-closing script with an end tag after it', '<script lang="ts"/></script>');
bad('script-unclosed', [`${SCRIPT}unclosed`], 'element_unclosed', 'A script without an end tag', '<script>\nlet a = 1;\n<p>a</p>\n');
bad('script-unclosed-attribute', [`${SCRIPT}unclosed`, `${SCRIPT}end-tag`], 'element_unclosed', '`</script` with a name after it is no end tag', '<script>let a = 1;</script foo>');
bad('script-end-tag-string', [`${SCRIPT}end-tag`, `${SCRIPT}js-parse-error`], 'js_parse_error', 'An end tag in a string literal ends the script', '<script>let a = "</script>";</script>');
good('script-end-tag-comment', [`${SCRIPT}end-tag`], 'runtime', 'An end tag in a line comment, with white space in it, ends the script', '<script>let a = 1; // </script\n ><p>{a}</p>', (c) => c.fragment.length === 1 && c.fragment[0].name === 'p');
bad('script-js-parse-error', [`${SCRIPT}js-parse-error`], 'js_parse_error', 'A script whose content is no module', '<p>a</p>\n<script>let = ;</script>');
bad('script-js-parse-error-ts', [`${SCRIPT}js-parse-error`], 'js_parse_error', 'A type annotation in a script of a component without TypeScript', '<script>let a: number = 1;</script>');
good('export-undeclared', [`${SCRIPT}export-undeclared`], 'compile', 'The instance script exports a name that the component does not declare, and one of the module script', '<script module>const b = 1;</script>\n<script>export { b, nope };</script>', (c) => c.scripts.length === 2);

good('export-names', [`${SCRIPT}export-undeclared`], 'runtime', 'The names in `export { a, b, isNaN }` of the instance script: the declaration of the instance script, that of the module script, and a global', '<script module>const a = 0, b = 1;</script>\n<script>const a = 2; export { a, b, isNaN };</script>\n<p>{b}</p>', (c) => c.scripts.length === 2);
/** Further lines of the test of a case. @type {Record<string, string[]>} */
const MORE = { 'export-names': ['assert.deepEqual([instance.a, instance.b, instance.isNaN], [2, 1, isNaN]);'] };

// ---- the content and the end tag of a style ------------------------------------------------------
bad('style-self-closing', [`${STYLE}self-closing`], TOKEN, 'A self-closing style', '<style media="a" />\n<p>a</p>');
bad('style-unclosed', [`${STYLE}unclosed`], TOKEN, 'A style with a style sheet and no end tag', '<p>a</p>\n<style>p{color:red}\n/* a */');
bad('style-unclosed-empty', [`${STYLE}unclosed`], TOKEN, 'The source text ends right after the start tag of a style', '<style>');
bad('style-unclosed-markup', [`${STYLE}unclosed-invalid-content`], 'css_expected_identifier', 'Markup after the content of a style without an end tag', '<style>p{color:red}\n<h1>a</h1>');
good('style-end-tag-text', [`${STYLE}end-tag-gt`], 'runtime', 'What follows `</style` without `>` is a text of the template', '<p>a</p><style>p{color:red}</stylex', (c) => c.styles.length === 1 && c.fragment[1].raw === 'x');
good('style-end-tag-space', [`${STYLE}end-tag-gt`], 'runtime', 'White space and an element after `</style` without `>`', '<p>a</p><style>p{color:red}</style <b>b</b>', (c) => c.fragment[1].raw === ' ' && c.fragment[2].name === 'b');
good('style-end-tag-eof', [`${STYLE}end-tag-gt`], 'runtime', 'The source text ends after `</style`', '<p>a</p><style>p{color:red}</style', (c) => c.styles.length === 1 && c.fragment.length === 1);

// ---- elements that are no scripts or styles of the component -------------------------------------
good('case-sensitive', ['source.structure.case-sensitive'], 'runtime', '`<sCRIPT>` and `<sTYLE>` begin elements of the template, and their contents are no script and no style sheet', '<sCRIPT type="a">x = ;</sCRIPT><p>b</p><sTYLE media="none">c d</sTYLE>', (c) => !c.scripts.length && !c.styles.length && c.fragment.length === 3 && c.fragment[0].name === 'sCRIPT' && c.fragment[0].regular);
good('case-sensitive-capital', ['source.structure.case-sensitive'], 'compile', '`<SCRIPT>` and `<Style>` begin component elements, and their contents are no script and no style sheet', '<script>let { SCRIPT, Style } = $props();</script>\n<SCRIPT>x = ;</SCRIPT><Style>c d</Style>', (c) => c.scripts.length === 1 && !c.styles.length && c.fragment[1].name === 'SCRIPT' && !c.fragment[1].regular && c.fragment[2].name === 'Style');
good('nested-script', ['source.structure.nested-script'], 'runtime', 'Scripts in an element and in a block are elements of the template with a text, in a component that has a module script and an instance script', '<script module>const a = 1;</script>\n<script>let b = a;</script>\n<div><script type="a">x = {;</script>c</div>{#if b}<script type="a">y = };</script>{/if}', (c) => c.scripts.length === 2 && JSON.stringify(c.fragment).includes('"raw":"x = {;"') && JSON.stringify(c.fragment).includes('"raw":"y = };"'));

// ---- <svelte:options> ----------------------------------------------------------------------------
const OPT = 'options.element.';
bad('options-eof-name', [`${OPT}eof`], EOF, 'The source text ends in the start tag, between two items', '<p>a</p>\n<svelte:options runes ');
bad('options-eof-quoted', [`${OPT}eof`], EOF, 'The source text ends in a quoted value, after an expression tag', '<svelte:options namespace="a{1}b');
bad('options-eof-equals', [`${OPT}eof`], EOF, 'The source text ends after the `=` of an attribute', '<svelte:options runes={true} namespace=');
bad('options-unclosed', [`${OPT}unclosed`], 'block_unclosed', 'No end tag, and nothing after the start tag', '<svelte:options runes={true}>');
bad('options-unclosed-content', [`${OPT}unclosed`], 'block_unclosed', 'No end tag, and nodes after the start tag', '<svelte:options runes={true}>\n<p>a</p>\n{#if a}b{/if}\n');

bad('options-eof-shorthand', [`${OPT}eof`], TOKEN, 'The source text ends after the identifier of a shorthand attribute, whose `}` is missing', '<svelte:options {a');
bad('options-unclosed-element', [`${OPT}unclosed`], 'element_unclosed', 'No end tag, and an element without its end tag in the content', '<svelte:options><p>');

// ---- the table for the comparison with the reference -----------------------------------------------
/** @type {string[]} */
const TABLE = [];
const WHOLE = [
	'<p>a</p><script module lang="ts" a=\'b c\' d=e>let a = "x"; // y\n</script\n><p>{a}</p>',
	'<b/><style media="a" lang=css b>p { color: red } /* a */ @media x { p { a: b } }</style ><i></i>',
	'<svelte:options runes={true} namespace="svg" /><p>a</p>'
];
for (const s of WHOLE) for (let k = 1; k <= s.length; k++) TABLE.push(s.slice(0, k));
const STARTS = ['', ' ', '/', ' /', ' =a', ' a', ' a=', ' a= ', ' a =b', ' a=b', ' a="b"', " a='b'", ' a="b', " a='b", ' a="b\'', ' a=\'b"', ' a=b"', ' a"b"', " a'", ' a="b""', ' a="b"c', ' "a"', ' a=b/', ' a={b}', ' a={"b"}', ' a="{b}"', ' a={b c}', ' a==b', ' a=/', ' a="', " a='", ' a=""', ' {a}', ' {...a}', ' a:b=c', ' a\n=b', ' a/b', ' é="ü"', ' a=b c=d', ' a="b" c', ' a="b > c"', ' a="b" / c', ' module', ' context=\'module"', ' <'];
const TAILS = ['', '>', '/>', '></T>', '>x="1"</T>', ">x='1'</T>", '></T', '></T a>', '>{</T>', '>p{}</T>x', '>p{}</T  x', '>p{}</T <b></b>', '/></T>'];
for (const T of ['script', 'style']) for (const a of STARTS) for (const b of TAILS) for (const pre of ['', '<p>a</p>\n']) TABLE.push(`${pre}<${T}${a}${b.replaceAll('T>', `${T}>`).replace(/T(?=$| )/, T)}`);
const CSS = ['', ' ', 'p{}', 'p{color:red}', '/* a', '/* a */', 'p{', 'p', 'p{}<', '<', '<!-- a', '<!-- a -->', '<b>', '@media', '@import "a";', 'p{}}', '{}', 'p{a:"}', "p{a:'</style>'}", 'p{a:b', 'a,', 'a>b{}', '&{}'];
for (const c of CSS) for (const e of ['', '</style>', '</style', '</styl', '</style\n', '</style x', '</stylex>', '</style >\n', '</style >y', '</style {1}', '</ style>', '</STYLE>', '</script>', '</style></style>']) TABLE.push(`<style>${c}${e}`, `<i></i><style a>${c}${e}<b></b>`);
const JS = ['', ' ', 'let a = 1', 'let a', 'let =', '"', '`', '/*', '//', '<', '{', '}', 'export { x }', 'export { x as y }', 'export {', 'await 1', 'return', 'let a: number', 'import a from "b"', '// </scrip'];
for (const c of JS) for (const e of ['', '</script>', '</script', '</script\n>', '</script x>', '</scriptx>', '</SCRIPT>', '</script></script>', '</script>`</script>', '</script>"</script>', '</script>*/</script>', '</ script>', '</style>']) for (const a of ['', ' lang="ts"', ' module']) TABLE.push(`<script${a}>${c}${e}`);
for (const n of ['SCRIPT', 'Script', 'STYLE', 'Style', 'scripts', 'script-a', 'scrip', 'styles', 'style.a', 'script:a', 'svelte:Options']) for (const r of ['>a</N>', '></N>', ' a="b">{1}</N>', '/>', ' />x', '>a = ;</N>']) for (const pre of ['', '<p></p>']) TABLE.push(`${pre}<${n}${r.replace('N', n)}`);
for (const w of ['<div>S</div>', '{#if a}S{/if}', '{#each a as b}S{/each}', '{#key a}x S y{/key}', '<svelte:head>S</svelte:head>', '{#snippet a()}S{/snippet}', '<p><b>S</b>S</p>']) for (const s of ['<script>a = ;</script>', '<script a="{b}">{</script>', '<style>{a}</style>', '<script></script>', '<script/>', '<script>a', '<script>a</script >']) for (const r of ['', '<script>let a</script>', '<style></style><script module></script>']) TABLE.push(w.replaceAll('S', s) + r);
const OPTIONS = ['', ' ', ' runes', ' runes ', ' runes=', ' runes= ', ' runes="', ' runes="a', " runes='a", ' runes="a"', ' runes=a', ' runes=a{1}', ' runes="a{1}', ' runes="a{1}b', ' runes={true}', ' runes={true} ', ' runes={true', ' runes={', ' {', ' {a', ' {a}', ' {...a}', ' {...a', ' // a', ' // a\n', ' /* a', ' /* a */', '/', ' /', ' runes ="a', ' runes "', ' on:click', ' on:click=', ' on:click="a', ' bind:a={b}', ' {@attach a}', ' {@attach a', ' runes="a" b', ' namespace="svg', ' runes=a"'];
for (const o of OPTIONS) for (const e of ['', '>', '/>', '></svelte:options>', '>a', '><p></p>', '><p>', '></p>', '></svelte:options', '>{#if a}b{/if}\n', '>{#if a}b', '>{', '><!-- a', '>{a} b <i/>']) TABLE.push(`<svelte:options${o}${e}`, `<b></b>\n<svelte:options${o}${e}`);

// ---- the model -----------------------------------------------------------------------------------
const all = [...CASES.map((c) => c.source), ...new Set(TABLE)];
/** @type {any[]} */
const outs = JSON.parse(
	execFileSync(BIN, ['source-code'], {
		input: JSON.stringify({ items: all.map((s) => ({ ...astItem(s), selfClosing: selfClosing(s) })) }),
		encoding: 'utf8',
		maxBuffer: 1 << 28
	})
);

/** The name and the span of the nodes that the reference and the model share. @param {any} n */
const sameNode = (n) => (n.type === 'Text' ? ['text', n.start, n.end] : /^(RegularElement|Component|SvelteComponent|TitleElement|SlotElement)$/.test(n.type) ? ['element', n.name, n.start, n.end] : ['other', n.start, n.end]);
/** @param {any} n */
const modelNode = (n) => (n.type === 'text' ? ['text', n.span.start, n.span.stop] : n.type === 'element' && !n.name.startsWith('svelte:') ? ['element', n.name, n.span.start, n.span.stop] : ['other', n.span.start, n.span.stop]);

/** What the reference makes of a source text. @param {string} source */
function reference(source) {
	try {
		const ast = /** @type {any} */ (parse(source, { modern: true }));
		const scripts = [ast.module, ast.instance].filter(Boolean).sort((a, b) => a.start - b.start);
		return JSON.stringify([
			scripts.map((s) => [s.start, s.end, s.attributes.map((/** @type {any} */ a) => [a.name, a.value === true ? null : a.value[0].data])]),
			ast.css ? [[ast.css.start, ast.css.end]] : [],
			ast.fragment.nodes.map(sameNode)
		]);
	} catch (e) {
		return /** @type {any} */ (e).code ?? /** @type {any} */ (e).message;
	}
}
/** The same of the model. @param {any} o */
const modelled = (o) =>
	o.code ??
	JSON.stringify([
		o.component.scripts.map((/** @type {any} */ s) => [s.span.start, s.span.stop, s.attributes.map((/** @type {any} */ a) => [a.name, a.value])]),
		o.component.styles.map((/** @type {any} */ s) => [s.start, s.stop]),
		o.component.fragment.map(modelNode)
	]);

/** Early errors, not syntax errors, that the reference reports while it parses a source text that the grammar matches. */
const EARLY = ['script_invalid_context', 'tag_invalid_name', 'svelte_meta_invalid_tag', 'svelte_options_invalid_attribute_value', 'svelte_options_invalid_attribute', 'svelte_options_unknown_attribute'];
/** Known differences that are not about the requirements of this package. @param {string} s @param {any} o @param {string} r */
const known = (s, o, r) =>
	(!o.code && EARLY.includes(r)) ||
	// an early error of a directive before the end of the source text (`on:click=/>`)
	r === 'directive_invalid_value' ||
	// the end of the source text in the name of an unknown special element
	(/<svelte:[a-z]*$/.test(s) && r === 'svelte_meta_invalid_tag') ||
	// sec-annex-f-css-comment-eof
	(/\/\*\s*$/.test(s) && r === 'unexpected_eof') ||
	// an end tag that matches no open element in the content of <svelte:options> (html.autoclose.end-tag-error)
	(/<svelte:options[^>]*><\/p>$/.test(s) && r === 'element_invalid_closing_tag');
let differences = 0;
all.forEach((s, k) => {
	const [m, r] = [modelled(outs[k]), reference(s)];
	if (m === r || known(s, outs[k], r)) return;
	differences++;
	if (differences <= 60) console.error(`the model and the reference differ for ${JSON.stringify(s)}\n  model:     ${m}\n  reference: ${r}`);
});
if (differences) {
	console.error(`${differences} of ${all.length} source texts differ`);
	process.exit(1);
}

// ---- the tests -----------------------------------------------------------------------------------
/** The text of the nodes of a component, with the values of the names of the cases. @param {any[]} nodes @returns {string} */
const text = (nodes) => nodes.map((n) => (n.type === 'text' ? n.raw : (n.children ?? []).map((/** @type {any} */ c) => (c.type === 'other' && !c.children.length ? '1' : text([c]))).join(''))).join('');
/** The number of elements with a name. @param {any[]} nodes @param {string} name @returns {number} */
const count = (nodes, name) => nodes.reduce((k, n) => k + (n.name?.toLowerCase() === name ? 1 : 0) + count(n.children ?? [], name), 0);

/** @type {Map<string, string>} */
const files = new Map();
CASES.forEach((c, k) => {
	const o = outs[k];
	if (files.has(`${c.name}/test.js`)) throw new Error(`two cases ${c.name}`);
	if (o.code !== (c.code ?? null)) throw new Error(`${c.name}: the model gives ${o.code}, the requirements ${c.code}`);
	if (c.is && !c.is(o.component)) throw new Error(`${c.name}: ${JSON.stringify(o.component)}`);
	const lines = [`	spec: ${JSON.stringify(c.spec)},`, `	description: ${JSON.stringify(`${c.what} (generated from the Lean model)`)},`, `	kind: '${c.kind ?? 'compile-error'}',`];
	if (c.code) lines.push(`	error: { code: ${JSON.stringify(c.code)} }`);
	else if (c.kind !== 'runtime') {
		// `context="module"` has its warning exactly when the value is `module` (Pkg01SourceText06.context_deprecated).
		const old = o.component.scripts.some((/** @type {any} */ s) => value(s, 'context') === 'module');
		lines.push(`	compileOptions: { runes: true },`, `	warnings: ${JSON.stringify(old ? ['script_context_deprecated'] : [])}`);
	} else {
		const f = o.component.fragment;
		const names = ['p', 'b', 'script', 'style'];
		lines.push(
			`	test({ target, assert${MORE[c.name] ? ', instance' : ''} }) {`,
			`		assert.equal(target.textContent.trim(), ${JSON.stringify(text(f).trim())});`,
			`		assert.deepEqual(${JSON.stringify(names)}.map((n) => target.querySelectorAll(n).length), ${JSON.stringify(names.map((n) => count(f, n)))});`,
			...(MORE[c.name] ?? []).map((l) => `		${l}`),
			`	}`
		);
	}
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/01-source-text-07.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax/Pkg01SourceText07*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
${lines.join('\n')}
});
`
	);
});

// ---- the files -----------------------------------------------------------------------------------
const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => !e.isDirectory()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
let changed = 0;
for (const [f, content] of files) {
	const p = path.join(OUT, f);
	if (fs.existsSync(p) && fs.readFileSync(p, 'utf8') === content) continue;
	changed++;
	if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
	else {
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, content);
	}
}
for (const f of present) {
	if (files.has(f)) continue;
	changed++;
	const p = path.join(OUT, f);
	if (check) console.error(`extra: ${path.relative(ROOT, p)}`);
	else {
		fs.rmSync(p);
		if (fs.readdirSync(path.dirname(p)).length === 0) fs.rmdirSync(path.dirname(p));
	}
}
console.log(`${KEY}: ${CASES.length} tests, ${changed} files ${check ? 'out of date' : 'written'}; ${all.length} source texts compared with the reference`);
if (check && changed) process.exit(1);
