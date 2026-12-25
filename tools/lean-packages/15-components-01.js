#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-15-components-01) for the syntax of
 * component elements (sec-component-elements-syntax) from the Lean model of the syntax
 * (formal/lean/SvelteSyntax, `svelte-model ast-component`, the function `syntaxErrorCmp` that the
 * theorems of Pkg15Components01Theorems.lean are about):
 *
 * - slash-*: a `/` in the start tag that is not immediately followed by `>`, after the name and
 *   after each kind of attribute, also as the last code point of the source text
 *   (component.syntax);
 * - start-eof-*: the source text ends after the name or after an attribute (component.syntax);
 * - accept-*: the forms of a component element (component.syntax), and regular elements that the end
 *   tag of the component closes (component.syntax.no-implicit-close);
 * - end-tag-*: end tags that name another element: another case, other dots, prefixes in both
 *   directions, regular and special elements, also inside a block in the component
 *   (component.syntax.end-tag);
 * - no-implicit-close-*: the end tag of an element that encloses the component
 *   (component.syntax.no-implicit-close);
 * - unclosed-*: the source text ends in the content, also in a block in it (component.syntax.unclosed);
 * - other-code-*: end tags in a component for which another requirement gives the code (void
 *   elements, elements closed by a start tag, malformed end tags).
 *
 * Each source text is put in several open constructs (`At` in the theorems). The script fails if
 * the model does not give the code that the requirement names.
 *
 * In `<Foo a={1}/ >` the `/` is part of the unquoted value; it is not a case of slash-*.
 *
 * Not generated: a source text that ends after `bind:` (its empty name is an error condition of its
 * own, directive_missing_name).
 *
 *   node tools/lean-packages/15-components-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-15-components-01');
const check = process.argv.includes('--check');

const SYNTAX = 'component.syntax';
const END = 'component.syntax.end-tag';
const IMPLICIT = 'component.syntax.no-implicit-close';
const UNCLOSED = 'component.syntax.unclosed';

/**
 * The open constructs around the component: the text before and after it.
 * @type {Record<string, [string, string, string]>}
 */
const CONTEXTS = {
	root: ['', '', 'at the component root'],
	element: ['<div>', '</div>', 'in a regular element'],
	li: ['<ul><li>a<li>', '</ul>', 'in an element whose end tag is omitted'],
	component: ['<Bar>', '</Bar>', 'in another component'],
	head: ['<svelte:head>', '</svelte:head>', 'in svelte:head'],
	if: ['{#if a}', '{/if}', 'in an if block'],
	else: ['{#each a as b}x{:else}', '{/each}', 'in the else clause of an each block'],
	snippet: ['{#snippet s()}', '{/snippet}', 'in a snippet block'],
	ts: ['<script lang="ts">let a = 1;</script>\n', '', 'after a TypeScript script']
};
const ALL = Object.keys(CONTEXTS);
const FEW = ['root', 'li', 'if', 'ts'];
const TWO = ['root', 'component'];

/** @typedef {{ name: string, spec: string[], what: string, source: string, code: string | null }} Case */
/** @type {Case[]} */
const cases = [];

/**
 * @param {string} name @param {string[]} spec @param {string} what @param {string} text
 * @param {string | null} code @param {string[]} contexts @param {boolean} [eof] the source text ends after `text`
 */
function add(name, spec, what, text, code, contexts, eof = false) {
	for (const c of contexts) {
		const [before, after, where] = CONTEXTS[c];
		cases.push({ name: `${name}-${c}`, spec, what: `${what}, ${where}`, source: before + text + (eof ? '' : after + '\n'), code });
	}
}

// ---- component.syntax: `/` not followed by `>` ----------------------------------------------------
/** @type {Array<[string, string, string, string[]]>} */
const SLASH = [
	['name-space', '<Foo / >', 'white space between / and > after the name', ALL],
	['name', '<Foo/ >', 'white space between / and > directly after the name', FEW],
	['name-text', '<Foo /a>', 'a name after /', FEW],
	['dotted', '<ui.Foo / >', 'white space between / and > after a dotted name', FEW],
	['boolean', '<Foo a / >', 'white space between / and > after an attribute without a value', ALL],
	['quoted', '<Foo a="1" /b />', 'a name after / and a quoted value', FEW],
	['expression', '<Foo a={1} / >', 'white space between / and > after an expression value', FEW],
	['shorthand', '<Foo {a}/ >', 'white space between / and > after a shorthand attribute', FEW],
	['spread', '<Foo {...a} / >', 'white space between / and > after a spread attribute', FEW],
	['attach', '<Foo {@attach a} / >', 'white space between / and > after an attach tag', FEW],
	['bind', '<Foo bind:a / >', 'white space between / and > after a directive', FEW],
	['on', '<Foo on:a={b} /b>', 'a name after / and a directive with a value', FEW],
	['comment', '<Foo /* c */ / >', 'white space between / and > after a comment', FEW],
	['brace-in-name', '<Foo x{ /y />', 'a name after / and an attribute whose name ends in {', FEW],
	['brace-after', '<Foo /{a}>', 'an expression after /', FEW],
	['marker-hash', '<Foo /#>', '# after /', TWO],
	['marker-colon', '<Foo /:>', ': after /', TWO],
	['content', '<Foo / >a</Foo>', 'white space between / and > with content and an end tag', FEW]
];
for (const [name, text, what, contexts] of SLASH) add(`slash-${name}`, [SYNTAX], `The / of a start tag is not immediately followed by >: ${what}`, text, 'expected_token', contexts);
for (const [name, text, what] of [
	['name', '<Foo /', 'after the name'],
	['attribute', '<Foo a /', 'after an attribute'],
	['dotted', '<ui.Foo/', 'directly after a dotted name']
])
	add(`slash-eof-${name}`, [SYNTAX], `The / of a start tag is the last code point of the source text, ${what}`, text, 'expected_token', FEW, true);

// ---- component.syntax: a start tag cut off by the end of the source text ----------------------------
/** @type {Array<[string, string, string, string[]]>} */
const START_EOF = [
	['name', '<Foo', 'after the name', ALL],
	['name-space', '<Foo ', 'after the name and white space', FEW],
	['dotted', '<ui.Foo', 'after a dotted name', FEW],
	['boolean', '<Foo a', 'after an attribute without a value', ALL],
	['boolean-space', '<Foo a ', 'after an attribute and white space', FEW],
	['quoted', '<Foo a="1"', 'after a quoted value', FEW],
	['unquoted', '<Foo a=b', 'after an unquoted value', FEW],
	['expression', '<Foo a={b}', 'after an expression value', FEW],
	['shorthand', '<Foo {a}', 'after a shorthand attribute', FEW],
	['spread', '<Foo {...a}', 'after a spread attribute', FEW],
	['attach', '<Foo {@attach a}', 'after an attach tag', FEW],
	['bind', '<Foo bind:a', 'after a binding', FEW],
	['on', '<Foo on:a={b}', 'after a directive with a value', FEW],
	['let', '<Foo let:a', 'after a let directive', TWO]
];
for (const [name, text, what, contexts] of START_EOF) add(`start-eof-${name}`, [SYNTAX], `The source text ends in the start tag of a component, ${what}`, text, 'unexpected_eof', contexts, true);

// ---- accepted component elements ------------------------------------------------------------------------
const PLAIN = ['root', 'element', 'component', 'if'];
/** @type {Array<[string, string[], string, string]>} */
const ACCEPT = [
	['self-closing', [SYNTAX], '<Foo/>', 'a self-closing tag'],
	['self-closing-attributes', [SYNTAX], '<Foo a b="1" c={2} {...a} />', 'a self-closing tag with attributes'],
	['empty', [SYNTAX, END], '<Foo></Foo>', 'a start tag and an end tag'],
	['end-tag-space', [SYNTAX, END], '<Foo>a</Foo\t\n >', 'white space after the name of the end tag'],
	['dotted', [SYNTAX, END], '<ui.Foo.Bar>a</ui.Foo.Bar>', 'a dotted name'],
	['lowercase-dotted', [SYNTAX, END], '<script.x>a</script.x>', 'a dotted name whose first part is the name of another element'],
	['dollar', [SYNTAX, END], '<Foo$>a</Foo$>', 'a name with $'],
	['non-ascii', [SYNTAX, END], '<\u00c9l\u00e9ment>a</\u00c9l\u00e9ment>', 'a name with code points outside ASCII'],
	['nested', [SYNTAX, END], '<Foo><Foo.a><Foo>x</Foo></Foo.a></Foo>', 'nested components'],
	['closes-one', [IMPLICIT], '<Foo><span>a</Foo>', 'a regular element that the end tag closes'],
	['closes-two', [IMPLICIT], '<Foo>x<span>a<b>b</b><i>c</Foo>', 'nested regular elements that the end tag closes'],
	['closes-prefix', [IMPLICIT], '<ui.p><p>a</ui.p>', 'a regular element whose name is a part of that of the component'],
	['closes-li', [IMPLICIT], '<Foo><ul><li>a<li>b</Foo>', 'elements with omitted end tags that the end tag closes'],
	['closes-cells', [IMPLICIT], '<Foo><table><tbody><tr><td>a<td>b</Foo>', 'a table that the end tag closes']
];
for (const [name, spec, text, what] of ACCEPT) add(`accept-${name}`, spec, `A component element is accepted: ${what}`, text, null, PLAIN);

// ---- component.syntax.end-tag ------------------------------------------------------------------------------
const INVALID = 'element_invalid_closing_tag';
/** @type {Array<[string, string, string, string[]]>} */
const END_TAG = [
	['case', '<Foo></foo>', 'a name that differs in case', ALL],
	['case-all', '<Foo></FOO>', 'a name in uppercase', FEW],
	['case-dotted', '<ui.Foo></ui.foo>', 'a dotted name that differs in case', FEW],
	['case-root', '<ui.Foo></UI.Foo>', 'a dotted name whose first part differs in case', FEW],
	['dotted', '<ui.Foo></ui.Bar>', 'another dotted name', FEW],
	['dotted-root', '<ui.Foo></ui>', 'the first part of a dotted name', FEW],
	['dotted-last', '<ui.Foo></Foo>', 'the last part of a dotted name', FEW],
	['dotted-longer', '<Foo></Foo.a>', 'a name with one more part', ALL],
	['dotted-dot', '<Foo></Foo.>', 'a name with a dot at the end', FEW],
	['other', '<Foo>a</Bar>', 'another component', FEW],
	['longer', '<Foo></Fooo>', 'a name that begins with that of the component', ALL],
	['longer-space', '<Foo></Fooo >', 'a longer name and white space', FEW],
	['shorter', '<Foo></Fo>', 'a name that is the beginning of that of the component', FEW],
	['element', '<Foo></b>', 'a regular element', FEW],
	['paragraph', '<Foo>a</p>', 'a regular element whose end tag may be omitted', FEW],
	['special', '<Foo></svelte:head>', 'a special element', TWO],
	['textarea', '<Foo></textarea>', 'textarea', TWO],
	['script', '<Foo></script>', 'script', TWO],
	['empty', '<Foo></>', 'an empty name', TWO],
	['after-node', '<Foo><b>x</b>{a}</foo>', 'a name that differs in case after complete nodes', FEW],
	['in-element', '<Foo><b>x</foo></Foo>', 'a name that differs in case, with a regular element left open', FEW],
	['in-element-longer', '<Foo><b>x</bb></Foo>', 'a name that begins with that of the regular element left open', FEW],
	['in-block', '<Foo>{#if a}</foo>{/if}</Foo>', 'a name that differs in case, in a block in the component', FEW],
	['in-block-element', '<Foo>{#key a}<b>x</Bar>{/key}</Foo>', 'another component, in a block, with a regular element left open', FEW]
];
for (const [name, text, what, contexts] of END_TAG) add(`end-tag-${name}`, [END], `An end tag that names another element while a component is the innermost open element: ${what}`, text, INVALID, contexts);

// ---- component.syntax.no-implicit-close ----------------------------------------------------------------------
/** @type {Array<[string, string, string]>} */
const IMPLICIT_CLOSE = [
	['paragraph', '<p><Foo></p>', 'the end tag of p'],
	['div', '<div>a<Foo>b</div>', 'the end tag of div'],
	['li', '<ul><li><Foo></li></ul>', 'the end tag of li'],
	['cell', '<table><tbody><tr><td><Foo></td></tr></tbody></table>', 'the end tag of td'],
	['paragraph-nested', '<p><b><Foo>a</p>', 'the end tag of p, two levels up'],
	['paragraph-in-block', '<p><Foo>{#if a}</p>', 'the end tag of p, in a block in the component'],
	['ancestor', '<div><b><Foo></div>', 'the end tag of an element two levels up'],
	['component', '<Bar><Foo></Bar>', 'the end tag of another component'],
	['component-longer', '<Foo.a><Foo></Foo.a>', 'the end tag of another component whose name begins with its name'],
	['left-open', '<div><Foo><b>x</div>', 'the end tag of div, with a regular element left open in the component'],
	['block', '<div>{#if a}<Foo></div>{/if}', 'the end tag of an element outside a block'],
	['in-block', '<Bar><Foo>{#if a}</Bar>', 'the end tag of another component, in a block in the component']
];
// (in the context `li`, a start tag has closed an li, and `</li>` has the code of other-code-autoclosed)
for (const [name, text, what] of IMPLICIT_CLOSE) add(`no-implicit-close-${name}`, [IMPLICIT], `A component is not closed by the end tag of an enclosing element: ${what}`, text, INVALID, name === 'li' ? FEW.filter((c) => c !== 'li') : FEW);
for (const [name, text, what] of [
	['start-tag', '<ul><li><Foo><li>a</ul>', 'a start tag that closes li closes no component (the error is at the end tag of ul)'],
	['p-div', '<p><Foo><div>a</div></p>', 'a start tag that closes p closes no component (the error is at the end tag of p)']
])
	add(`no-implicit-close-${name}`, [IMPLICIT], `A component is not closed implicitly: ${what}`, text, INVALID, FEW);

// ---- component.syntax.unclosed ---------------------------------------------------------------------------------
/** @type {Array<[string, string, string, string[]]>} */
const UNCLOSED_CASES = [
	['empty', '<Foo>', 'after the start tag', ALL],
	['text', '<Foo>a', 'after text', ALL],
	['dotted', '<ui.Foo a={1}>a', 'after text in a component with a dotted name', FEW],
	['element', '<Foo> <b>x</b>', 'after a complete element', FEW],
	['void', '<Foo><br>', 'after a void element', FEW],
	['component', '<Foo><Bar/>', 'after a complete component', FEW],
	['inner-closed', '<Foo><Foo>a</Foo>', 'after the end tag of a component with the same name', FEW],
	['expression', '<Foo>{a}', 'after an expression tag', FEW],
	['comment', '<Foo><!--a-->', 'after a comment', FEW],
	['block', '<Foo>{#if a}b{/if}', 'after a complete block', FEW],
	// a block is open in the content; the component is still the innermost open element
	['in-if', '<Foo>{#if a}', 'in an if block in the component', FEW],
	['in-if-text', '<Foo>x{#if a}<b>y</b>z', 'after text in an if block in the component', FEW],
	['in-else', '<Foo>{#if a}x{:else}', 'in the else clause of an if block in the component', FEW],
	['in-each', '<Foo>{#each a as b}x', 'in an each block in the component', FEW],
	['in-each-else', '<Foo>{#each a as b}x{:else}y', 'in the else clause of an each block in the component', FEW],
	['in-await', '<Foo>{#await a}x', 'in an await block in the component', FEW],
	['in-await-then', '<Foo>{#await a then b}x', 'in the then clause of an await block in the component', FEW],
	['in-key', '<Foo>{#key a}x', 'in a key block in the component', FEW],
	['in-snippet', '<Foo>{#snippet t()}x', 'in a snippet block in the component', FEW],
	['in-blocks', '<Foo>{#key a}{#if a}x', 'in nested blocks in the component', FEW]
];
for (const [name, text, what, contexts] of UNCLOSED_CASES) add(`unclosed-${name}`, [UNCLOSED], `The source text ends while a component is the innermost open element, ${what}`, text, 'block_unclosed', contexts, true);

// ---- end tags in a component for which another requirement gives the code -----------------------------------------
/** @type {Array<[string, string, string, string, string]>} */
const OTHER = [
	['void', 'markup.void.end-tag', '<Foo></br>', 'void_element_invalid_content', 'the end tag of a void element'],
	['void-in-element', 'markup.void.end-tag', '<Foo><b></input></Foo>', 'void_element_invalid_content', 'the end tag of a void element, with a regular element left open'],
	['autoclosed', 'html.autoclose.end-tag-error-autoclosed', '<Foo><p>a<div></div></p></Foo>', 'element_invalid_closing_tag_autoclosed', 'the end tag of an element that a start tag closed'],
	['no-gt', 'markup.error.expected-token', '<Foo></Foo a>', 'expected_token', 'an end tag with something after its name'],
	['no-gt-other', 'markup.error.expected-token', '<Foo></Bar a>', 'expected_token', 'an end tag with another name and something after it'],
	['space-before-name', 'markup.error.expected-token', '<Foo></ Foo>', 'expected_token', 'an end tag with white space before its name']
];
for (const [name, spec, text, code, what] of OTHER) add(`other-code-${name}`, [spec], `In a component, ${what}`, text, code, FEW);

const names = new Set(cases.map((c) => c.name));
if (names.size !== cases.length) throw new Error('two tests have the same name');

const outs = await runAst(cases.map((c) => astItem(c.source)), { command: { cmd: BIN, args: ['ast-component'], cwd: ROOT } });

const header = `// Generated by tools/lean-packages/15-components-01.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg15Components01Theorems.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
for (const [i, c] of cases.entries()) {
	const code = outs[i].ok ? null : outs[i].error.code;
	if (code !== c.code) {
		console.error(`${c.name}: the model gives ${code}, the requirement ${c.code}: ${JSON.stringify(c.source)}`);
		process.exitCode = 1;
	}
	const expect = code === null ? `kind: 'compile'` : `kind: 'compile-error',\n\terror: { code: ${JSON.stringify(code)} }`;
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`${header}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.what} (generated from the Lean model)`)},
	${expect}
});
`
	);
}

if (process.exitCode) process.exit();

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
console.log(`${cases.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
