#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-01-source-text-06) for the start tags of the
 * top-level `script` and `style` elements (sec-component-structure-early-errors,
 * sec-component-structure-warnings) and the `svelte-ignore` comment before a script
 * (sec-script-svelte-ignore), the work package 01-source-text-06, from the Lean model of the static
 * semantics (formal/lean/SvelteStatic/Pkg01SourceText06*.lean, Annex D): `svelte-model check-scripts`
 * runs `checkIgnores`, the function that the theorems of the package are about, on the abstract syntax
 * that the model itself constructs from the source text (`ast-int`).
 *
 * A test compares the code of the error (`tagError`, the first error of the attributes of the scripts, or
 * the only code of the errors), or the multiset of all the warnings. A nested `style` element is also
 * rendered: the expected HTML is written from the nodes that the model gives.
 *
 * For the values of `generics` and the attributes of a top-level `style` element, the generator also compares
 * the whole output of the reference (the client and the server JavaScript, and the CSS) with that for the
 * component without them (`bare`): the theorems are about the diagnostics only.
 *
 * The script also compares, for the cases and for TABLE (pairs of attributes, values, names, positions of a
 * comment), the code or the warnings of the model with those of `compile` of the reference, and stops if
 * they differ. It stops too if a hypothesis of the theorems does not hold for a component without errors
 * (`spansNested`, `outside`, `inCode`), or if another value of `generics` or other attributes of the styles
 * change the diagnostics of the model (`unread`).
 *
 * Not generated: a start tag with a repeated name and another error (the repeated name is reported first; the
 * specification does not order them), and in runes mode a word that is no warning code in the comment before
 * a `script` element (sec-annex-f-ignore-script), and a comment that names `store_rune_conflict`, which the
 * reference does not suppress (sec-annex-f-store-conflict-ignore).
 *
 *   node tools/lean-packages/01-source-text-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { compile } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { codesInput } from '../lean-check/codes.js';
import { extInput } from '../lean-check/es.js';
import { a11yExtras } from '../lean-check/a11y.js';
import { sideTable, declarations } from '../lean-check/unified.js';
import { rekey, run } from '../lean-check/unified-run.js';
import { jsFacts } from '../lean-check/js-facts.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-01-source-text-06';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

const ORDER = 'source.script.attribute-check-order';
const DEPRECATED = 'source.script.context-deprecated';
const CONTEXT = 'source.script.context-value';
const DUPLICATE = 'source.script.duplicate';
const GENERICS = 'source.script.generics';
const MODULE = 'source.script.module-value';
const RESERVED = 'source.script.reserved-attribute';
const IGNORE = 'source.script.svelte-ignore';
const IGNORE_PARSE = 'source.script.svelte-ignore-parse';
const SCOPE = 'source.script.svelte-ignore-scope';
const UNKNOWN = 'source.script.unknown-attribute';
const STATIC = 'source.static-attribute.duplicate';
const NESTED = 'source.structure.nested-style';
const STYLE = 'source.style.attributes';
const STYLES = 'source.style.duplicate';

/** @typedef {{ name: string, spec: string[], runes?: boolean, what: string, source: string, render?: boolean, files?: Record<string, string> }} Case */
/** @type {Case[]} */
const CASES = [];
/** @param {string} name @param {string[]} spec @param {string} what @param {string} source @param {{ runes?: boolean, render?: boolean, files?: Record<string, string> }} [more] */
const add = (name, spec, what, source, more = {}) => CASES.push({ name, spec, what, source: `${source}\n`, ...more });

/** @param {string} attributes @param {string} [body] */
const script = (attributes, body = '') => `<script${attributes && ` ${attributes}`}>${body && `\n\t${body.replace(/\n/g, '\n\t')}\n`}</script>`;
const RUNES = { runes: true };
const LEGACY = { runes: false };

// ---- the errors of the attributes ------------------------------------------------------------------
add('order-context-reserved', [ORDER, CONTEXT], '`context` with a wrong value before a reserved name', script('context="foo" server'));
add('order-reserved-context', [ORDER, RESERVED], 'A reserved name before `context` with a wrong value', script('server context="foo"'));
add('order-module-context', [ORDER, MODULE], '`module` with a value before `context` without a value', script('module="" context'));
add('order-context-module', [ORDER, CONTEXT], '`context` without a value before `module` with a value', script('context module=""'));
add('order-module-reserved', [ORDER, MODULE], '`module` with a value before two reserved names', script('lang="ts" foo module={true} default client'));
add('order-reserved-module', [ORDER, RESERVED], 'A reserved name before `module` with a value, after attributes without errors', script('module generics="T"\n\ttest="a"\n\tcontext="a"'));
add('order-second-script', [ORDER, CONTEXT], 'The first error of the second script, whose first script has none', `${script('module')}\n${script('lang="ts" context="instance" worker')}`);
add('reserved-client', [RESERVED], 'The reserved name `client`', script('client'));
add('reserved-worker', [RESERVED], 'The reserved name `worker` with a value, in a module script', script('module worker="a"'));
add('module-value-true', [MODULE], 'A `module` attribute with the value `true`', script('module="true"'));
add('context-reference', [CONTEXT], 'A value of `context` that a character reference makes different from `module`', script('context="module&#33;"'));
add('context-space', [CONTEXT], 'A value of `context` with white space around `module`', script('context=" module"'));

// ---- duplicates --------------------------------------------------------------------------------------
add('duplicate-module', [DUPLICATE], '`context="module"` and `module` are the same context', `${script('context="module"')}\n${script('')}\n${script('module')}`);
add('duplicate-instance', [DUPLICATE], 'Two instance scripts with a module script and markup between them', `${script('lang="ts"')}\n<p>a</p>\n${script('module')}\n${script('generics="T"')}`);
add('style-duplicate', [STYLES], 'Two top-level style elements with markup between them', '<style lang="css">\n\tp { color: red; }\n</style>\n<p>a</p>\n{#if true}<style></style>{/if}\n<style media="print"></style>');
add('attribute-duplicate-script', [STATIC], 'A `script` element with two attributes with the same name and different values', `${script('module')}\n${script('lang="ts" generics="T" lang')}`);
add('attribute-duplicate-style', [STATIC], 'A `style` element with two attributes with the same name', '<style foo Foo foo="a"></style>');
add('attribute-no-duplicate', [STATIC, STYLE], 'The same names in different elements, and names that differ in case', `${script('module lang="ts"')}\n${script('lang="ts"')}\n<style lang LANG Lang="a"></style>`, RUNES);

// ---- warnings of the start tag -----------------------------------------------------------------------
add('unknown', [UNKNOWN], 'One warning for each unknown attribute of both scripts, with and without a value, and names that differ from the known ones in case', `${script('type="module" module Module')}\n${script('Lang src="" lang="ts" generics="T" {foo} on:click="a" servers')}`, RUNES);
add('unknown-legacy', [UNKNOWN, DEPRECATED], 'Unknown attributes in legacy mode, and no warning about `context="module"`', `${script('context="module" context-module')}\n${script('type="text/javascript"')}`, LEGACY);
add('context-deprecated', [DEPRECATED, CONTEXT], 'In runes mode one warning for the `context` attribute of the module script, also when a character reference spells its value', `${script('context="&#109;odule"', 'export const a = 1;')}\n${script('', 'let b = a;')}\n{b}`, RUNES);
add('context-deprecated-rune', [DEPRECATED], 'A rune puts the component in runes mode, and the module script also has a `module` attribute', `${script('module context="module"')}\n${script('', 'let b = $state(1);')}\n{b}`);
add('context-legacy', [DEPRECATED], 'The same component without runes gives no warning', `${script('module context="module"')}\n${script('', 'let b = 1;')}\n{b}`);
add('context-module-runes', [DEPRECATED], 'In runes mode `module` gives no warning', `${script('module')}\n${script('')}`, RUNES);

// ---- attributes that are not read ---------------------------------------------------------------------
add('generics', [GENERICS], 'Values of `generics` that are no type parameters, without TypeScript', `${script('module generics="< {T}"')}\n${script('generics=")( const"', 'let a = 1;')}\n{a}`, RUNES);
add('generics-ts', [GENERICS], 'Values of `generics` that are no type parameters, with TypeScript', `${script('module lang="ts" generics="T extends"')}\n${script('lang="ts" generics', 'let a: number = 1;')}\n{a}`, RUNES);
add('generics-types', [GENERICS], 'Type parameters with TypeScript', `${script('lang="ts" generics="T extends { a: 1 }, U = Record<string, T>"', 'let { a }: { a: T } = $props();')}\n{a}`, RUNES);
add('style-attributes', [STYLE], 'A `style` element with names that are reserved for `script`, directive and expression syntax, and any values', '<p>a</p>\n\n<style lang="scss" server context="foo" module="" bind:a=1 {...b} {@html on:c={d} generics="<" type=\'&lt;\' media>\n\tp { color: red; }\n</style>', RUNES);

// ---- nested style elements ----------------------------------------------------------------------------
add('nested-style', [NESTED], '`style` elements in an element, `svelte:head` and blocks beside a top-level one', '<svelte:head><style>a {}</style></svelte:head>\n<div><style server lang="x">{}</style><p><style>b {}</style></p></div>\n{#each [1] as i}<style>{i}</style>{/each}\n{#snippet s()}<style></style>{/snippet}\n{@render s()}\n<p>a</p>\n\n<style>\n\tp { color: red; }\n</style>', RUNES);
add('nested-style-only', [NESTED], '`style` elements inside elements are rendered as elements with their source text', '<div><style>a > b { content: "{c}&amp;"; }</style><section>x<style></style></section>{#if true}<style>{1}</style>{/if}</div>', { runes: true, render: true });

// ---- the comment before a script ------------------------------------------------------------------------
const S = 'state_referenced_locally';
const P = 'perf_avoid_inline_class';
/** @param {string} data */
const ignore = (data) => `<!-- svelte-ignore ${data} -->`;
const MOD = script('module', `export function f() {\n\treturn new (class {})();\n}`);
const INST = script('', 'let a = $state(0);\nlet b = a;\nclass A {\n\tc = [a];\n}\nA;');
add('ignore', [IGNORE], 'The comments before the module and the instance script suppress the listed warnings anywhere in the script', `${ignore(P)}${MOD}\n<p>x</p>\n${ignore(`${P}, ${S}`)}\n\n${INST}\n{b}`, RUNES);
add('ignore-codes', [IGNORE], 'Warnings with other codes, and those of the other script, are reported', `${ignore(S)}\n${MOD}\n${ignore(P)}\n${INST}\n{b}`, RUNES);
add('ignore-legacy', [IGNORE], 'In legacy mode the comment lists the codes without commas', `${ignore('foo export-let-unused')}\n${script('', 'export let a;\nexport let b;')}`, LEGACY);
add('ignore-parse', [IGNORE_PARSE, UNKNOWN, DEPRECATED], 'The comments do not suppress the warnings of the start tag of the script', `${ignore('script_unknown_attribute, script_context_deprecated')}\n${script('context="module" foo')}\n${ignore('script_unknown_attribute')}${script('bar baz="1"')}`, RUNES);
// all the warnings of the analysis that the code of a script can have, without and with the comment
const RUNES_CODES = [S, P, 'perf_avoid_nested_class', 'non_reactive_update', 'legacy_component_creation', 'bidirectional_control_characters'];
const RUNES_JS = 'import C from \'./C.svelte\';\nlet a = $state(0);\nlet b = a;\nlet n = 1;\nexport function f() {\n\tn = 2;\n\tclass A {}\n\treturn [A, new (class {})()];\n}\nif (b > 1) {\n\tnew C({ target: null });\n}\nconst s = "\\u202a";';
const RUNES_ALL = (/** @type {string} */ comment) => `<p>x</p>\n${comment}\n${script('', RUNES_JS)}\n\n{b}{n}{s}`;
const LEGACY_CODES = ['export_let_unused', 'reactive_declaration_invalid_placement', 'reactive_declaration_module_script_dependency'];
const LEGACY_ALL = (/** @type {string} */ comment) => `${script('module', 'let m = 1;\nexport function g() {\n\tm = 2;\n}')}\n${comment}\n${script('', 'export let a;\nlet d;\nlet x;\n$: d = m;\nfunction f() {\n\t$: x = 1;\n}\nf();')}\n\n{d}{x}`;
const EMPTY = { '/C.svelte': '<p>c</p>\n' };
add('ignore-none-runes', [IGNORE], 'Without a comment before the script, every warning of the script is reported in runes mode', RUNES_ALL('<!-- c -->'), { ...RUNES, files: EMPTY });
add('ignore-all-runes', [IGNORE], 'The comment before the script suppresses each of these warnings in runes mode', RUNES_ALL(ignore(RUNES_CODES.join(', '))), { ...RUNES, files: EMPTY });
add('ignore-none-legacy', [IGNORE], 'Without a comment before the script, every warning of the script is reported in legacy mode', LEGACY_ALL('<!-- c -->'), LEGACY);
add('ignore-all-legacy', [IGNORE], 'The comment before the script suppresses each of these warnings in legacy mode', LEGACY_ALL(ignore(LEGACY_CODES.join(' '))), LEGACY);
/** @type {Array<[string, string, string, string]>} */
const SEPARATORS = [
	['element', 'An element and an expression tag', '<b></b>', '{1}'],
	['text', 'Text that is not white space, and a character reference to one', 'x', '&#x200b;'],
	['comment', 'Another comment', '<!-- c -->', `\n${ignore('a11y_hidden')}\n`],
	['block', 'Blocks', '{#if true}x{/if}', '{#key 1}x{/key}'],
	['tag', 'An `{@html}` tag and a boundary', '{@html 1}', '<svelte:boundary>x</svelte:boundary>']
];
for (const [name, what, one, two] of SEPARATORS) add(`scope-${name}`, [SCOPE], `${what} between the comment and each script`, `${ignore(P)}${one}${MOD}\n${ignore(S)}${two}${INST}\n{b}`, RUNES);
add('scope-options', [SCOPE], 'A `<svelte:options>` element between the comment and the script', `${ignore(S)}\n<svelte:options runes />\n${INST}\n{b}`);
add('scope-style', [SCOPE], 'A top-level `style` element without text after it between the comment and the module script; the comment directly before the instance script applies', `${ignore(P)}<style></style>${MOD}\n${ignore(S)}\n<p>x</p>${ignore(S)}${INST}`, RUNES);
add('scope-script', [SCOPE], 'The module script without text after it between the comment and the instance script', `${ignore(`${S}, ${P}`)}${MOD}${INST}\n{b}`, RUNES);
add('scope-style-text', [SCOPE, IGNORE], 'With white space after the `style` element the comment applies to the script', `${ignore(P)}<style></style>\n${MOD}\n{f}`, RUNES);

// ---- the table for the comparison with the reference -----------------------------------------------
/** @type {Array<{ source: string, runes?: boolean, bare?: string }>} */
const TABLE = [];
for (const code of RUNES_CODES) for (const more of ['', '\n', '<b></b>', '<!-- c -->']) TABLE.push({ source: RUNES_ALL(`${ignore(code)}${more}`), runes: true });
for (const code of LEGACY_CODES) for (const more of ['', '\n', '<b></b>', '<!-- c -->']) TABLE.push({ source: LEGACY_ALL(`${ignore(code)}${more}`), runes: false });
for (const v of ['T', '{T}', 'T,U', '\'"\'', '"\'"']) for (const runes of [true, false]) TABLE.push({ source: `${script(`generics=${v}`, 'let a = 1;')}{a}`, bare: `${script('', 'let a = 1;')}{a}`, runes });
const BAD = ['server', 'client="a"', 'worker', 'test=""', 'default', 'module="module"', 'module=""', 'context', 'context="foo"', 'context={"module"}', 'context=\'Module\''];
const NAME = (/** @type {string} */ a) => a.split('=')[0];
const GOOD = ['lang="ts"', 'foo', 'generics="T"', 'module', 'context="module"'];
for (const a of [...BAD, ...GOOD]) {
	TABLE.push({ source: script(a) }, { source: `${script(a)}${script('foo')}` }, { source: `${script('module')}${script(a)}` }, { source: `${script('')}\n${script(a)}` });
	for (const b of [...BAD, ...GOOD]) if (NAME(a) !== NAME(b)) TABLE.push({ source: script(`${a} ${b}`) }, { source: script(`x ${a}\n${b} y`), runes: true });
	else if (a === b) TABLE.push({ source: script(`${a} foo ${a}`).replace(/ (server|client="a"|worker|test=""|default|module=".*?"|context(=\S+)?) foo \1/, ' lang foo lang') }, { source: `<style ${a} b ${NAME(a)}></style>` });
}
for (const v of ['', 'T', '<', '>', '{', '}', '{x}', '`', '/*', '//', ')(', 'const', 'T extends', 'T,', '1', '&lt;T&gt;', 'T = $state(0)', '$props', 'é', '\u202a', '</script', 'await x', "'"]) {
	for (const ts of ['', 'lang="ts" ']) for (const runes of [true, false]) TABLE.push({ source: `${script(`${ts}generics="${v}"`, 'let a = 1;')}{a}`, bare: `${script(ts.trim(), 'let a = 1;')}{a}`, runes }, { source: script(`${ts}module generics="${v}"`), runes });
	TABLE.push({ source: `<p></p><style a="${v}" ${v.replace(/[\s"'=/>]/g, '') || 'b'}>p{color:red}</style>`, bare: '<p></p><style>p{color:red}</style>', runes: true });
}
for (const v of ['module', '&#109;odule', 'modul&#101;', '&#x6d;odule', '&amp;module', 'module ', '\tmodule', 'MODULE', 'mod ule', 'module\u00a0', '&nbsp;module']) for (const runes of [true, false]) TABLE.push({ source: script(`context="${v}"`), runes });
for (const n of ['type', 'src', 'Server', 'defaults', 'CONTEXT', 'Module', 'generic', 'lang:ts', '{lang}', 'é', 'this', 'runes', 'test-a', '$', '__proto__', 'constructor']) TABLE.push({ source: script(n), runes: true }, { source: script(`module ${n}="a"`), runes: false });
const PARTS = [ignore(S), '<!-- c -->', 'x', '\n', '<b></b>', '{1}', '<style></style>', script('module'), '<svelte:options />', '<svelte:window />', '&#32;', '&nbsp;'];
for (const a of PARTS) for (const b of PARTS) for (const c of PARTS) {
	const once = [a, b, c].filter((p) => /style|<script|svelte:/.test(p));
	if ([a, b, c].includes(ignore(S)) && new Set(once).size === once.length) TABLE.push({ source: `${a}${b}${c}${INST}`, runes: true });
}
for (const a of ['<div>S</div>', '<svelte:head>S</svelte:head>', '{#if true}S{/if}', '{#each [] as x}S{/each}', '{#await 1}S{/await}', '{#key 1}S{/key}', '{#snippet f()}S{/snippet}', '<svelte:boundary>S</svelte:boundary>', '<p><b>SS</b></p>']) for (const b of ['', '<style>p{}</style>', '<style></style><style></style>']) TABLE.push({ source: `<p></p>${a.replaceAll('S', '<style media media2>{</style>')}${b}`, runes: true });

// ---- the model -----------------------------------------------------------------------------------
const FILENAME = 'main.svelte';
const NO_FACTS = { comments: [], nodes: [], parens: [], literals: [] };
/**
 * The output of `check-scripts` for each source text, and its abstract syntax.
 * @param {Array<{ source: string, runes?: boolean }>} list
 */
async function model(list) {
	const options = list.map((c) => (c.runes === undefined ? {} : { runes: c.runes }));
	const convs = list.map((c, k) => {
		try {
			return convert(c.source, options[k]);
		} catch {
			return null; // the reference parser rejects the start tag: its JavaScript is not needed
		}
	});
	const items = list.map((c, k) => {
		const item = astItem(c.source, { fragments: convs[k]?.syntax.fragments ?? [] });
		return { ...item, declarations: declarations(c.source, item) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	const inputs = list.map((c, k) => {
		if (!asts[k].ok) throw new Error(`the model does not parse ${JSON.stringify(c.source)}: ${JSON.stringify(asts[k].error)}`);
		const component = asts[k].component;
		const conv = convs[k] ?? { syntax: { externals: [], fragments: [] }, static: { bound: [], sites: [] }, options: { runes: null, customElement: false, experimentalAsync: false } };
		const rk = rekey(component, conv.syntax, conv.static);
		const input = codesInput({ ...conv, component, syntax: rk.syntax, static: rk.static }, c.source, options[k], { filename: FILENAME, warnings: [] });
		const { renderer, text } = a11yExtras(input.component, options[k], []);
		const known = !!convs[k];
		return { ...input, es: known ? extInput(input, c.source).es : [], renderer, text, side: sideTable(c.source), js: known ? jsFacts(c.source) : NO_FACTS };
	});
	const outs = run('check-scripts', inputs);
	return outs.map((/** @type {any} */ o, /** @type {number} */ k) => {
		const at = JSON.stringify(list[k].source);
		if (o.error) throw new Error(`${at}: ${o.error}`);
		if (!o.unread) throw new Error(`${at}: the check reads the value of generics or the attributes of a style`);
		const errors = [...new Set(o.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code))];
		if (errors.length) {
			if (errors.length > 1 && !o.tagError) throw new Error(`${at}: the model reports ${errors}`);
			return { error: o.tagError?.code ?? errors[0], component: asts[k].component };
		}
		for (const h of ['spansNested', 'outside', 'inCode']) if (!o[h]) throw new Error(`${at}: ${h} does not hold`);
		return { warnings: o.diagnostics.map((/** @type {any} */ d) => d.code).sort(), comments: o.comments, component: asts[k].component };
	});
}

/** The error or the warnings of the reference. @param {{ source: string, runes?: boolean }} c */
function reference({ source, runes }) {
	try {
		return { warnings: compile(source, { filename: FILENAME, runes }).warnings.map((w) => w.code).sort() };
	} catch (e) {
		return { error: /** @type {any} */ (e).code ?? /** @type {any} */ (e).message };
	}
}

/** The whole output of the reference. @param {string} source @param {boolean | undefined} runes */
const output = (source, runes) =>
	JSON.stringify(['client', 'server'].map((generate) => {
		const { js, css } = compile(source, { filename: FILENAME, runes, generate: /** @type {any} */ (generate) });
		return [js.code, css?.code];
	}));

const all = [...CASES, ...TABLE];
const outs = await model(all);
const show = (/** @type {any} */ o) => (o.error ? `error ${o.error}` : `warnings ${o.warnings}`);
let differences = 0;
all.forEach((c, k) => {
	const ref = reference(c);
	if (show(ref) === show(outs[k])) return;
	differences++;
	console.error(`the model and the reference differ for ${/** @type {any} */ (c).name ?? ''} (runes: ${c.runes})\n${c.source}\nmodel:     ${show(outs[k])}\nreference: ${show(ref)}\n`);
});
for (const { source, bare, runes } of TABLE) {
	if (bare === undefined || output(source, runes) === output(bare, runes)) continue;
	differences++;
	console.error(`the output of the reference differs for\n${source}\nand\n${bare}\n`);
}
if (differences) {
	console.error(`${differences} of ${all.length} components differ`);
	process.exit(1);
}

// ---- the tests -----------------------------------------------------------------------------------
/** The HTML of the nodes of a component without attributes and expressions. @param {any[]} nodes @returns {string} */
const html = (nodes) =>
	nodes
		.map((n) => {
			if (n.text) return n.text.t.data;
			if (n.element) return `<${n.element.e.name}>${html(n.element.e.children)}</${n.element.e.name}>`;
			if (n.ifBlock) return html(n.ifBlock.b.branches[0].body);
			throw new Error(`no HTML for ${JSON.stringify(n)}`);
		})
		.join('');

/** @type {Map<string, string>} */
const files = new Map();
CASES.forEach((c, k) => {
	const o = outs[k];
	if (/^(order|reserved|module-value|duplicate|style-duplicate|attribute-duplicate)/.test(c.name) !== !!o.error && !/^context-(reference|space)$/.test(c.name)) throw new Error(`${c.name}: ${show(o)}`);
	if (/^scope-(?!style-text)/.test(c.name) && !o.warnings.includes(S) && !o.warnings.includes(P)) throw new Error(`${c.name}: no warnings`);
	const listed = c.name === 'ignore-none-runes' ? RUNES_CODES : c.name === 'ignore-none-legacy' ? LEGACY_CODES : [];
	if (listed.some((w) => !o.warnings.includes(w))) throw new Error(`${c.name}: ${o.warnings}`);
	if (/^(ignore|ignore-all-.*|scope-style-text)$/.test(c.name) && o.warnings.length) throw new Error(`${c.name}: ${o.warnings}`);
	const lines = [`	spec: ${JSON.stringify(c.spec)},`, `	description: ${JSON.stringify(`${c.what} (generated from the Lean model)`)},`];
	lines.push(`	kind: '${c.render ? 'runtime' : o.error ? 'compile-error' : o.warnings.length ? 'compile-warning' : 'compile'}',`);
	if (c.runes !== undefined) lines.push(`	compileOptions: { runes: ${c.runes} },`);
	if (o.error) lines.push(`	error: { code: ${JSON.stringify(o.error)} }`);
	else if (c.render) {
		const styles = [...JSON.stringify(o.component.fragment).matchAll(/"name":"style"/g)].length;
		const text = html(o.component.fragment).trim();
		lines.push(`	html: ${JSON.stringify(text)},`, `	warnings: ${JSON.stringify(o.warnings)},`, `	test({ target, assert }) {`, `		assert.equal(target.innerHTML.replace(/<!--.*?-->/g, '').trim(), ${JSON.stringify(text)});`, `		assert.equal(target.querySelectorAll('style').length, ${styles});`, `	}`);
	} else lines.push(`	warnings: ${JSON.stringify(o.warnings)}`);
	files.set(`${c.name}/main.svelte`, c.source);
	for (const [f, text] of Object.entries(c.files ?? {})) files.set(`${c.name}${f}`, text);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/01-source-text-06.js from the Lean model of the static semantics
// (formal/lean/SvelteStatic/Pkg01SourceText06*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
${lines.join('\n')}
});
`
	);
});

// ---- the files -----------------------------------------------------------------------------------
if (new Set(CASES.map((c) => c.name)).size !== CASES.length) throw new Error('two cases have the same name');
const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
if (check) {
	/** @type {string[]} */
	const problems = present.filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${CASES.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${CASES.length} tests written, ${all.length} components compared with the reference`);
}
