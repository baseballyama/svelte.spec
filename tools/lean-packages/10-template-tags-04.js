#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-10-template-tags-04) for the names that
 * snippet blocks, const tags and declaration tags declare, from the Lean models `svelte-model
 * template-names` (formal/lean/SvelteStatic/Pkg10TemplateTags04*.lean) and `svelte-model
 * exported-snippet` (formal/lean/SvelteRender/Pkg10TemplateTags04*.lean), the functions that the
 * theorems of the package are about. The expected values are those of the models:
 *
 * - const-*, let-*, parameter-*, duplicate-*, export-*, export-valid-*: a component that the model accepts is a
 *   `compile` test, and one with an error a `compile-error` test with the code of the model
 *   (const.assignment, decl.const-binding, snippet.parameter-assignment, snippet.duplicate,
 *   snippet.export.invalid, snippet.export.valid);
 * - scope-*, outside-*, prop-*, module-*: components that show what references of a name denote;
 *   the text that a reference shows is that of the declaration that the model gives for it
 *   (decl.scope, snippet.scope.not-outside, snippet.props.named-scope,
 *   snippet.export.module-visible);
 * - render-*: a component that renders the snippets that another one exports, at the mount and
 *   after updates (snippet.export.valid).
 *
 * The syntax trees and the abstract syntax are those of `svelte/compiler` `parse`: only the parser
 * is taken from the reference.
 *
 * Not generated:
 *
 * - a snippet parameter as a name of a destructuring target or as the head of a `for`-`in` or
 *   `for`-`of` statement, which the reference accepts (sec-annex-f-assign-patterns);
 * - the server modes for a snippet in the children of an element, whose name the reference leaks
 *   there (sec-annex-f-snippet-server-scope), and the server mode for an attribute with the name of
 *   a declaration tag among the children of its element (sec-annex-f-element-attribute-scope);
 * - the client modes for a default value of a snippet parameter with the name of a snippet of the
 *   body, which the reference reads there (sec-annex-f-pattern-default-scope);
 * - two parameters of a snippet with one name: `parse` rejects them with `js_parse_error`;
 * - an attribute of a component element that reads the name of a snippet prop of the element: the
 *   reference reads the snippet, which it declares around the call of the component;
 * - the key of an each block that reads the name of a snippet of the body: the reference reads the
 *   outer binding.
 *
 *   node tools/lean-packages/10-template-tags-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { cpMap, esConverter, extInput } from '../lean-check/es.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const KEY = '90-formal-pkg-10-template-tags-04';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

/** @typedef {{ name: string, spec: string[], source: string, description: string, runes?: boolean, html?: string, modes?: string[], child?: string }} Case */
/** @type {Case[]} */
const cases = [];
/**
 * Adds a group of cases: [key, source text, description, more?].
 * @param {string} prefix @param {string[]} spec
 * @param {Array<[string, string, string, Partial<Case>?]>} rows
 */
function group(prefix, spec, rows) {
	for (const [key, source, description, more] of rows)
		cases.push({ name: `${prefix}-${key}`, spec, source: `${source}\n`, description, runes: true, ...more });
}
const script = (/** @type {string} */ s, attrs = '') => `<script${attrs}>\n\t${s}\n</script>\n\n`;
const button = (/** @type {string} */ e) => `<button onclick={() => { ${e} }}>x</button>`;
const LEGACY = { runes: false };

// ---- assignments ---------------------------------------------------------------------------------
group('const', ['const.assignment'], [
	['assign', `{#if true}{@const a = 1}${button('a = 2;')}{/if}`, 'an assignment to a const tag'],
	['assign-legacy', `{#each [1] as x}{@const a = x}{#if a}${button('a = 2;')}{/if}{/each}`, 'an assignment in a nested fragment to a const tag in legacy mode', LEGACY],
	['update', `{#if true}{@const { x: [a] } = { x: [1] }}${button('a++;')}{/if}`, 'an update of a name of the pattern of a const tag'],
	['pattern', `{#if true}{@const a = 1}${button('let b; [b, a] = [1, 2];')}{/if}`, 'a const tag in a destructuring assignment'],
	['bind', `{#if true}{@const { a } = { a: 1 }}<input bind:value={a} />{/if}`, 'a binding to a name of the pattern of a const tag'],
	['bind-legacy', `{#if true}{@const value = 1}<input bind:value />{/if}`, 'a shorthand binding to a const tag in legacy mode', LEGACY],
	['bind-this', `{#if true}{@const a = null}<div bind:this={a}></div>{/if}`, 'bind:this with a const tag'],
	['component', `${script(`import Child from './Child.svelte';`)}<Child>{@const a = 1}{#snippet s()}<Child bind:value={a} />{/snippet}</Child>`, 'a component binding, in a snippet, to a const tag of the content of a component'],
	['snippet-body', `{#snippet s()}{@const a = 1}${button('const f = () => { a ??= 2; };')}{/snippet}`, 'an assignment in a function to a const tag of the body of a snippet'],
	['allowed', `{#if true}{@const a = { b: 1 }}${button('a.b = 2; { let a = 1; a = 2; }')}<input bind:value={a.b} />{/if}`, 'a property of a const tag, and an inner variable with its name']
]);
group('let', ['decl.const-binding'], [
	['bind-const', `{#if true}{const a = 'x'}<input bind:value={a} />{/if}`, 'a binding to a {const} tag'],
	['bind-const-state', `{const a = $state('x')}<input bind:value={a} />`, 'a binding to a {const} tag of the root fragment initialized with $state'],
	['bind-const-derived', `{#if true}{const a = $derived('x')}<input bind:value={a} />{/if}`, 'a binding to a {const} tag initialized with $derived'],
	['bind-const-pattern', `{#if true}{const b = 1, { a } = { a: 1 }}<div bind:clientWidth={a}></div>{/if}`, 'a binding to a name of the second declarator of a {const} tag'],
	['bind-const-component', `${script(`import Child from './Child.svelte';`)}{#if true}{const a = $state('x')}<Child bind:value={a} />{/if}`, 'a component binding to a {const} tag'],
	['bind-const-nested', `{#if true}{const a = 'x'}{#each [1] as x}<input bind:value={a} />{x}{/each}{/if}`, 'a binding in a nested fragment to a {const} tag'],
	['bind-const-this', `<section>{const a = null}<div bind:this={a}></div></section>`, 'bind:this with a {const} tag'],
	['bind-let', `{#if true}{let a = $state('x')}{const o = $state({ b: 'x' })}<input bind:value={a} /><input bind:value={o.b} />{/if}`, 'bindings to a {let} tag and to a property of a {const} tag']
]);
const snippet = (/** @type {string} */ s, params = 'a') => `{#snippet s(${params})}${s}{/snippet}`;
group('parameter', ['snippet.parameter-assignment'], [
	['assign', snippet(button('a = 2;')), 'an assignment to a snippet parameter'],
	['nested', snippet(`{#if a}<p>{#each [1] as x}${button('const f = () => (a += x);')}{/each}</p>{/if}`), 'an assignment in a function in nested fragments of the snippet body'],
	['update', snippet(button('--a;'), 'b, { x: [{ a = 1 }] } = {}'), 'an update of a name of the pattern of the second parameter'],
	['bind', snippet('<input bind:value={a} />', '{ a }'), 'a binding to a name of the pattern of a snippet parameter'],
	['bind-this-legacy', snippet('<div bind:this={a}></div>'), 'bind:this with a snippet parameter in legacy mode', LEGACY],
	['allowed', snippet(`${button('a.done = true; a.n++; { let a = 1; a = 2; }')}<input bind:value={a.x} />`), 'a property of a snippet parameter, and an inner variable with its name']
]);

// ---- duplicates ----------------------------------------------------------------------------------
const s1 = '{#snippet a()}1{/snippet}';
group('duplicate', ['snippet.duplicate'], [
	['root', `${s1}${s1}`, 'two snippets with one name in the root fragment'],
	['branch', `{#if true}${s1}<p>x</p>${s1}{/if}`, 'two snippets with one name in a branch of an if block'],
	['element', `<div>${s1}${s1}</div>`, 'two snippets with one name in the children of an element'],
	['props', `${script(`import Child from './Child.svelte';`)}<Child>${s1}${s1}</Child>`, 'two snippet props with one name'],
	['const-tag', `{#if true}${s1}{@const a = 1}{/if}`, 'a snippet and a const tag'],
	['parameter-const-tag', snippet('{@const a = 1}', '{ a }'), 'a parameter of a snippet and a const tag of its body'],
	['parameter-declaration-tag', snippet('{let { a } = { a: 1 }}'), 'a parameter of a snippet and a name of a declaration tag of its body'],
	['parameter-snippet', snippet(s1, 'b, ...a'), 'a rest parameter of a snippet and a snippet of its body'],
	['instance', `${script('let a = 1;')}${s1}`, 'a snippet of the root fragment and a variable of the instance script'],
	['each-context', `{#each [1] as a}{a}${s1}{/each}`, 'a context name of an each block and a snippet of its body'],
	['each-index', `{#each [1] as x, a}{x}${s1}{/each}`, 'the index of an each block and a snippet of its body'],
	['then', `{#await 1 then { a }}{a}${s1}{/await}`, 'a name of a {:then} pattern and a snippet of the branch'],
	['declaration-tag', `<div>{let a = 1}${s1}</div>`, 'a declaration tag and a snippet in the children of an element'],
	['instance-function', `${script('function a() {}')}${s1}`, 'a snippet of the root fragment and a function of the instance script'],
	['reactive', `${script('$: a = 1;')}${s1}`, 'a snippet of the root fragment and an implicit declaration of a reactive statement', LEGACY],
	['accepted-module', `${script('const a = 1;', ' module')}${s1}`, 'a snippet of the root fragment and a constant of the module script'],
	['accepted-nested', `${script('let a = 1;')}{#each [1] as x}{x}${s1}{/each}<p>${s1}</p>{#snippet b(a)}{a}{/snippet}`, 'snippets of nested fragments and a parameter with the name of a variable of the instance script'],
	['accepted', `${s1}{#if true}${s1}{:else}${s1}{/if}\n{#snippet b(a)}{#if a}${s1}{/if}{/snippet}\n{#snippet c(c)}{c}{/snippet}`, 'snippets with one name in the root fragment and in the branches of an if block, a parameter and a snippet of a nested fragment, and a parameter with the name of its snippet']
]);

// ---- invalid exports -----------------------------------------------------------------------------
const exportA = script('export { a };', ' module');
group('export', ['snippet.export.invalid'], [
	['instance', `${exportA}${script('const x = 1;')}{#snippet a()}{x}{/snippet}`, 'an exported snippet that references the instance script'],
	['instance-parameter', `${exportA}${script('const x = 1;')}{#snippet a(p = x)}{p}{/snippet}`, 'an exported snippet that references the instance script in a default value of a parameter'],
	['through', `${exportA}${script('const x = 1;')}{#snippet a()}{@render b()}{/snippet}\n{#snippet b()}{#if true}{@render c()}{/if}{/snippet}\n{#snippet c()}{x}{/snippet}`, 'an exported snippet that references the instance script through two other snippets'],
	['declaration-tag', `${exportA}{const x = 1}\n{#snippet a()}{x}{/snippet}`, 'an exported snippet that references a declaration tag of the root fragment'],
	['store', `${script(`import { x } from './x.js';\n\texport { a };`, ' module')}{#snippet a()}{$x}{/snippet}`, 'an exported snippet that references a store subscription'],
	['props', `${exportA}{#snippet a()}{$$props.x}{/snippet}`, 'an exported snippet that references $$props in legacy mode', LEGACY],
	['element', `${exportA}<div>${s1}</div>`, 'an exported snippet in the children of an element'],
	['branch', `${exportA}{#if true}${s1}{/if}`, 'an exported snippet in a branch of an if block'],
	['nested', `${exportA}{#snippet b()}${s1}{/snippet}`, 'an exported snippet in the body of another snippet'],
	['alias', `${script('export { a as c, b };', ' module')}${script('const x = 1;')}{#snippet a(b)}{b}{/snippet}\n{#snippet b()}{x}{/snippet}`, 'one exported snippet that is exportable and one that references the instance script'],
	['cycle', `${exportA}${script('const x = 1;')}{#snippet a()}{@render b()}{/snippet}\n{#snippet b()}{#if false}{@render a()}{/if}{x}{/snippet}`, 'an exported snippet that references the instance script through a snippet that uses it'],
	['attribute', `${exportA}${script('let x = $state(1);')}{#snippet a()}<button onclick={() => x++}>x</button>{/snippet}`, 'an exported snippet that references the instance script in an event handler'],
	['member', `${exportA}${script('const x = 1;')}{#snippet a(o)}{o.x}{#each [1] as x}{x}{/each}{@const y = { x: 2 }}{y.x}{/snippet}`, 'an exported snippet that has the name of a variable of the instance script only as a property and as an inner declaration']
]);
group('export-valid', ['snippet.export.valid'], [
	['recursive', `${exportA}${script('const x = 1;')}{#snippet a(n)}{n}{#if n}{@render b(n - 1)}{/if}{/snippet}\n{#snippet b(n)}{@render a(n)}{/snippet}\n{x}`, 'an exported snippet that uses itself through another snippet'],
	['import', `${exportA}${script(`import Child from './Child.svelte';`)}{#snippet a()}<Child />{Math.max(1, 2)}{/snippet}`, 'an exported snippet that references an import of the instance script and a global'],
	['locals', `${exportA}${script('const x = 1;')}{#snippet a({ x })}<button onclick={(e) => { const y = x; console.log(e, y); }}>{x}</button>{#each [1] as z, i (z)}{z}{i}{/each}{/snippet}`, 'an exported snippet that declares every name that it references'],
	['nested', `${exportA}{#snippet a()}{#snippet b()}b{/snippet}{const c = 1}{@render b()}{c}{/snippet}`, 'an exported snippet with a snippet and a declaration tag in its body']
]);

// ---- what references denote ----------------------------------------------------------------------
/** The outer declarations of the name `b`. @type {Array<[string, string, string]>} */
const OUTERS = [
	['none', '', 'no outer declaration'],
	['instance', script(`const «b=outer» = 'outer';`), 'a constant of the instance script']
];
const CHILD = `<script>\n\tlet { t, b, children } = $props();\n</script>\n\n<p title={t}>{@render b?.()}{@render children?.()}</p>\n`;
/** `[[label]]` is an expression tag that shows the value of the name `b` when it is a string and its
 *  type otherwise, and in the HTML what it shows. @param {string} t */
const refs = (t) => t.replace(/\[\[([\w-]+)\]\]/g, (_, l) => `{show(typeof ‹${l}|b› === 'undefined' ? undefined : ‹${l}-value|b›)}`);
const shown = (/** @type {string} */ t) => t.replace(/\[\[([\w-]+)\]\]/g, '{{$1}}');
const SHOW = `<script module>\n\tconst show = (v) => (typeof v === 'string' ? v : typeof v);\n</script>\n\n`;
/** @param {string} prefix @param {string[]} spec @param {Array<[string, string, string, string, Partial<Case>?]>} rows */
function matrix(prefix, spec, rows) {
	for (const [key, template, html, what, more] of rows)
		for (const [outer, decl, about] of OUTERS) {
			let scripts = SHOW + decl;
			if (more?.child) scripts = scripts.includes('<script>') ? scripts.replace('<script>', `<script>\n\timport Child from './Child.svelte';`) : scripts + script(`import Child from './Child.svelte';`);
			cases.push({ name: `${prefix}-${key}-${outer}`, spec, source: `${scripts}${refs(template).replace(/\n/g, '')}\n`, html: shown(html), description: `${what}, with ${about}`, runes: true, ...more });
		}
}
matrix('scope', ['decl.scope'], [
	['div', `<i>[[before]]</i>\n<div>{let «b=inner» = 'inner'}<i>[[in]]</i><p>[[nested]]{#if true}[[deep]]{/if}</p></div>\n<div>[[sibling]]</div>`, '<i>[[before]]</i><div><i>[[in]]</i><p>[[nested]][[deep]]</p></div><div>[[sibling]]</div>', 'a {let} tag in the children of an element'],
	['nested', `<section><div>{const { x: [«b=inner»] } = { x: ['inner'] }}[[in]]</div><p>[[sibling]]</p></section>`, '<section><div>[[in]]</div><p>[[sibling]]</p></section>', 'a name of the pattern of a {const} tag in a nested element'],
	['component', `<Child t="t">{let «b=inner» = 'inner'}[[in]]</Child>\n<i>[[after]]</i>`, '<p title="t">[[in]]</p><i>[[after]]</i>', 'a {let} tag in the content of a component element', { child: CHILD }],
	['dynamic', `<svelte:element this={'div'}>{const «b=inner» = $state('inner')}[[in]]</svelte:element>\n<i>[[after]]</i>`, '<div>[[in]]</div><i>[[after]]</i>', 'a {const} tag with state in the children of svelte:element'],
	['boundary', `<svelte:boundary>{let «b=inner» = 'inner'}<b>[[in]]</b></svelte:boundary>\n<i>[[after]]</i>`, '<b>[[in]]</b><i>[[after]]</i>', 'a {let} tag in the content of svelte:boundary'],
	['start-tag', `<div title=[[start]]>{const «b=inner» = 'inner'}[[in]]</div>`, '<div title="[[start]]">[[in]]</div>', 'an attribute of the element whose children have a {const} tag', { modes: ['client', 'hydrate'] }],
	['component-start-tag', `<Child t=[[start]]>{const «b=inner» = 'inner'}[[in]]</Child>`, '<p title="[[start]]">[[in]]</p>', 'an attribute of the component element whose content has a {const} tag', { child: CHILD }],
	['shadowed', `<div>{let «b=inner» = 'inner'}<p>{let «b=innermost» = 'innermost'}[[deep]]</p>[[in]]</div>[[after]]`, '<div><p>[[deep]]</p>[[in]]</div>[[after]]', 'two {let} tags with one name in nested elements']
]);
const SNIP = `{#snippet «b=(snippet)»()}<b>s</b>{/snippet}`;
matrix('outside', ['snippet.scope.not-outside'], [
	['element', `<div>${SNIP}{@render ‹r|b›()}[[in]]</div>\n<i>[[after]]</i>`, '<div><b>s</b>[[in]]</div><i>[[after]]</i>', 'a snippet in the children of an element', { modes: ['client'] }],
	['if', `{#if true}${SNIP}{@render ‹r|b›()}{#if true}[[in]]{/if}{/if}\n{#if false}x{:else}<i>[[sibling]]</i>{/if}`, '<b>s</b>[[in]]<i>[[sibling]]</i>', 'a snippet in a branch of an if block'],
	['each', `{#each [1] as x}${SNIP}{x}{@render ‹r|b›()}[[in]]{/each}\n{#each [] as x}x{:else}<i>[[else]]</i>{/each}<i>[[after]]</i>`, '1<b>s</b>[[in]]<i>[[else]]</i><i>[[after]]</i>', 'a snippet in the body of an each block'],
	['each-else', `{#each [] as x}[[body]]{:else}${SNIP}{@render ‹r|b›()}[[in]]{/each}\n<i>[[after]]</i>`, '<b>s</b>[[in]]<i>[[after]]</i>', 'a snippet in the {:else} branch of an each block'],
	['await', `{#await 1 then x}${SNIP}{x}{@render ‹r|b›()}[[in]]{/await}\n<i>[[after]]</i>`, '1<b>s</b>[[in]]<i>[[after]]</i>', 'a snippet in the {:then} branch of an await block'],
	['key', `{#key 1}${SNIP}{@render ‹r|b›()}[[in]]{/key}\n<i>[[after]]</i>`, '<b>s</b>[[in]]<i>[[after]]</i>', 'a snippet in a key block'],
	['snippet', `{#snippet f()}${SNIP}{@render ‹r|b›()}[[in]]{/snippet}\n{@render f()}<i>[[after]]</i>`, '<b>s</b>[[in]]<i>[[after]]</i>', 'a snippet in the body of another snippet'],
	['parameter', `{#snippet f(p = typeof ‹default|b›)}${SNIP}{p}{@render ‹r|b›()}[[in]]{/snippet}\n{@render f()}`, '{{typeof default}}<b>s</b>[[in]]', 'a snippet in the body of another snippet, read in a default value of its parameters', { modes: ['server'] }],
	['else-if', `{#if false}x{:else if true}${SNIP}{@render ‹r|b›()}[[in]]{/if}\n<i>[[after]]</i>`, '<b>s</b>[[in]]<i>[[after]]</i>', 'a snippet in an {:else if} branch'],
	['boundary', `<svelte:boundary>${SNIP}{@render ‹r|b›()}[[in]]</svelte:boundary>\n<i>[[after]]</i>`, '<b>s</b>[[in]]<i>[[after]]</i>', 'a snippet in the content of svelte:boundary']
]);
matrix('prop', ['snippet.props.named-scope'], [
	['component', `<Child t="t">${SNIP}[[in]]{#if true}[[nested]]{/if}</Child>\n<i>[[after]]</i>`, '<p title="t"><b>s</b>[[in]][[nested]]</p><i>[[after]]</i>', 'a snippet prop, read in the content and after the component element', { child: CHILD }],
	['sibling', `<Child t="1">${SNIP}</Child>\n<Child t="2">[[sibling]]</Child>`, '<p title="1"><b>s</b></p><p title="2">[[sibling]]</p>', 'a snippet prop of one component element, read in the content of another', { child: CHILD }],
	['nested', `<Child t="1">${SNIP}<Child t="2">[[in]]</Child></Child>[[after]]`, '<div title="1"><b>s</b><div title="2">[[in]]</div></div>[[after]]', 'a snippet prop of a component element, read in the content of a component element in its content', { child: CHILD.replaceAll('p title', 'div title').replace('</p>', '</div>') }],
	['dynamic', `<svelte:component this={Child} t="t">${SNIP}[[in]]</svelte:component>\n<i>[[after]]</i>`, '<p title="t"><b>s</b>[[in]]</p><i>[[after]]</i>', 'a snippet prop of svelte:component', { child: CHILD }]
]);

const typeofB = script(`const inner = typeof ‹module|b›;\n\texport const read = () => [inner, typeof ‹function|b›].join();`, ' module');
group('module', ['snippet.export.module-visible'], [
	['visible', `${typeofB.replace('const inner = typeof ‹module|b›', 'const inner = [1].map(() => typeof ‹module|b›).join()')}${SNIP}\n<i>{read()}</i>`, 'an exportable snippet, in the module script', { html: '<i>{{typeof module}},{{typeof function}}</i>' }],
	['user', `${typeofB}{#snippet «b=(snippet)»(p)}{read}{p}{@render c()}{/snippet}\n{#snippet c()}c{/snippet}\n<i>{read()}</i>`, 'a snippet that uses the module script and another exportable snippet, in the module script', { html: '<i>{{typeof module}},{{typeof function}}</i>' }],
	['instance', `${typeofB}${script('const x = 1;')}{#snippet «b=(snippet)»()}{x}{/snippet}\n<i>{read()}</i>{@render ‹r|b›()}`, 'a snippet that references the instance script, in the module script', { html: '<i>{{typeof module}},{{typeof function}}</i>1' }],
	['through', `${typeofB}${script('const x = 1;')}{#snippet «b=(snippet)»()}{@render c()}{/snippet}\n{#snippet c()}{x}{/snippet}\n<i>{read()}</i>`, 'a snippet that uses one that references the instance script, in the module script', { html: '<i>{{typeof module}},{{typeof function}}</i>' }],
	['nested', `${typeofB}{#if true}${SNIP}{@render ‹r|b›()}{/if}\n<i>{read()}</i>`, 'a snippet in a branch of an if block, in the module script', { html: '<b>s</b><i>{{typeof module}},{{typeof function}}</i>' }],
	['shadowed', `${typeofB.replace('const inner', `const «b=module» = 'module';\n\tconst inner`)}${script('const x = 1;')}{#snippet «b=(snippet)»()}{x}{/snippet}\n<i>{read()}</i>{@render ‹r|b›()}`, 'a snippet that is not exportable and a constant of the module script with its name, in the module script', { html: '<i>{{typeof module}},{{typeof function}}</i>1' }],
	['global', `${script('const read = () => typeof ‹module|name›;', ' module')}${script('const x = 1;')}{#snippet «name=(snippet)»()}{x}{/snippet}\n<i>{typeof ‹template|name›}</i>{@render ‹r|name›()}`, 'a snippet that is not exportable, in the template of a component whose module script reads its name', { html: '<i>{{typeof template}}</i>1' }]
]);

// ---- exported snippets that another component renders --------------------------------------------
/**
 * `module` are the values of the module script of the exporter, `steps` the values of the importer:
 * the first at the mount, the next ones assigned by its export `set`.
 * @type {Array<{ name: string, description: string, module: Record<string, string>, exports: string, snippets: string, more?: string, imports: Array<[string, string]>, template: string, steps: Array<Record<string, string>>, runes?: boolean }>}
 */
const exporters = [
	{ name: 'render-parameters', description: 'a snippet with parameters that reads the module script', module: { m: "'m'" }, exports: 'a', snippets: `{#snippet a(p, { q } = { q: 'd' })}<i>{p}{q}{m}</i>{/snippet}`, imports: [['a', 'a']], template: `{@render a(n)}{@render a('x', { q: n })}`, steps: [{ n: '1' }, { n: '2' }] },
	{ name: 'render-renamed', description: 'two snippets exported and imported with other names, one of which renders the other', module: {}, exports: 'a as c, b as a', snippets: `{#snippet a(p)}<i>a{p}</i>{/snippet}\n{#snippet b(p)}<b>b{@render a(p)}</b>{/snippet}`, imports: [['c', 'x'], ['a', 'y']], template: `{@render x(n)}{@render y(n)}`, steps: [{ n: "'1'" }, { n: "'2'" }] },
	{ name: 'render-closure', description: 'a snippet whose free names are also names of the importer', module: { n: "'module'" }, exports: 'a', snippets: `{#snippet a(p)}<i>{n}{p}{@render b()}</i>{/snippet}\n{#snippet b()}<b>exporter</b>{/snippet}`, imports: [['a', 'a']], template: `{#snippet b()}<b>importer</b>{/snippet}\n{@render a(n)}{@render b()}`, steps: [{ n: "'1'" }, { n: "'2'" }] },
	{ name: 'render-blocks', description: 'a snippet with blocks and a const tag, rendered in an each block', module: {}, exports: 'a', snippets: `{#snippet a(p)}{@const d = p * 2}{#if d > 2}<i>{d}</i>{:else}<b>{d}</b>{/if}{/snippet}`, imports: [['a', 'a']], template: `{#each xs as x}{@render a(x)}{/each}`, steps: [{ xs: '[1, 2]' }, { xs: '[2, 1, 3]' }, { xs: '[]' }] },
	{ name: 'render-legacy', description: 'a snippet of a component in legacy mode with an instance script that it does not use', module: {}, exports: 'a', snippets: `{#snippet a(p)}<i>{p}</i>{/snippet}`, more: script("export let y = 'y';").trimEnd() + '\n\n<p>{y}</p>', imports: [['a', 'a']], template: `{@render a?.(n)}`, steps: [{ n: '1' }, { n: '2' }], runes: false }
];

// ---- the models ----------------------------------------------------------------------------------
/** Removes the marks of a source text: `«name=text»` is a declaration whose value has the text, and
 *  `‹label|name›` a reference. @param {string} text */
function unmark(text) {
	let out = '';
	/** @type {Map<number, string>} */
	const decls = new Map();
	/** @type {Map<string, number>} */
	const at = new Map();
	let last = 0;
	for (const m of text.matchAll(/«([\w$]+)=([^»]*)»|‹([\w-]+)\|([\w$]+)›/g)) {
		out += text.slice(last, m.index);
		last = m.index + m[0].length;
		if (m[1]) decls.set(out.length, m[2]);
		else {
			if (at.has(m[3])) throw new Error(`label ${m[3]} twice`);
			at.set(m[3], out.length);
		}
		out += m[1] ?? m[4];
	}
	return { source: out + text.slice(last), decls, at };
}

/** The nodes that the model keeps as `node`s and `esConverter` removes. */
const KEEP = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression', 'ExportDefaultDeclaration']);
/** @param {any} n @returns {any} */
function keep(n) {
	if (Array.isArray(n)) return n.map(keep);
	if (!n || typeof n !== 'object' || n instanceof RegExp) return n;
	/** @type {any} */
	const o = {};
	for (const k of Object.keys(n)) o[k] = k === 'metadata' || k === 'loc' ? undefined : keep(n[k]);
	if (KEEP.has(o.type)) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.expression ?? o.declaration };
	if (o.type === 'ExportNamedDeclaration' && o.declaration) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.declaration };
	return o;
}
const TEMPLATE = /^(Root|Fragment|Text|Comment|.*Tag|.*Block|Attribute|SpreadAttribute|.*Directive|RegularElement|Component|Svelte[A-Z].*|SlotElement|TitleElement)$/;

/** The syntax trees of the statements of the scripts and of the fragments of the template of a
 *  component (no case has a `let:` directive). @param {string} source */
function treesOf(source) {
	const ast = /** @type {any} */ (parse(source, { modern: true }));
	const { conv } = esConverter(cpMap(source));
	/** @type {any[]} */
	const trees = [];
	const js = (/** @type {any} */ n) => trees.push(JSON.parse(JSON.stringify(conv(keep(n))).replaceAll('"type":"Keep:', '"type":"')));
	for (const s of [ast.module, ast.instance]) if (s) s.content.body.forEach(js);
	const visit = (/** @type {any} */ n) => {
		if (Array.isArray(n)) return void n.forEach(visit);
		if (!n || typeof n !== 'object' || typeof n.type !== 'string') return;
		if (n.type === 'BlockStatement' || !TEMPLATE.test(n.type)) return void js(n);
		if (n.type === 'ConstTag') return void [n.declaration.declarations[0].id, n.declaration.declarations[0].init].forEach(js);
		if (n.type === 'DeclarationTag') return void js(n.declaration);
		for (const k of Object.keys(n)) {
			if (['metadata', 'module', 'instance', 'css', 'options', 'comments', 'loc'].includes(k)) continue;
			// the name of a snippet block is in the abstract syntax
			if (n.type === 'SnippetBlock' && k === 'expression') continue;
			visit(n[k]);
		}
	};
	visit(ast.fragment);
	return trees;
}

/** @param {string} command @param {any} input */
const model = (command, input) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
/** @param {string} name @param {string} source @param {boolean} runes */
function inputOf(name, source, runes) {
	if (/[^\x00-\x7f]/.test(source)) throw new Error(`${name}: the source text is not ASCII`);
	try {
		const base = extInput(convert(source, { runes }), source);
		return { ...base, trees: treesOf(source) };
	} catch (e) {
		throw new Error(`${name}: ${/** @type {any} */ (e).message}`);
	}
}

const q = (/** @type {any} */ v) => JSON.stringify(v);
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
/** @param {{ name: string, spec: string[], description: string }} c @param {string} command @param {string} kind @param {string[]} fields */
function writeTest(c, command, kind, fields) {
	if (files.has(`${c.name}/test.js`)) throw new Error(`two cases have the name ${c.name}`);
	stats[kind] = (stats[kind] ?? 0) + 1;
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/10-template-tags-04.js from the Lean model \`${command}\` (Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n` +
			[`spec: ${q(c.spec)}`, `description: ${q(`${c.description} (generated from the Lean model)`)}`, `kind: '${kind}'`, ...fields].map((f) => `\t${f}`).join(',\n') +
			`\n});\n`
	);
}
/** Checks an output of `template-names` and gives its error code. @param {string} name @param {any} r @param {boolean} runes */
function codeOf(name, r, runes) {
	if (r.error) throw new Error(`${name}: ${r.error}`);
	if (r.assignments.mode !== (runes ? 'runes' : 'legacy')) throw new Error(`${name}: the mode is ${r.assignments.mode}`);
	for (const [h, v] of Object.entries({ ...r.scopes.hypotheses, ...r.hypotheses })) if (v !== true) throw new Error(`${name}: the hypothesis ${h} does not hold`);
	const all = [...r.scopes.errors, ...r.exports.diagnostics, ...r.assignments.diagnostics].filter((d) => d.severity === 'error').map((d) => d.code);
	const codes = [...new Set(all)];
	// the specification does not order early errors
	if (codes.length > 1) throw new Error(`${name}: several codes: ${codes}`);
	return codes[0];
}

const marked = cases.map((c) => unmark(c.source));
const outs = model('template-names', cases.map((c, k) => inputOf(c.name, marked[k].source, c.runes !== false)));
cases.forEach((c, k) => {
	const r = outs[k];
	const { source, decls, at } = marked[k];
	const code = codeOf(c.name, r, c.runes !== false);
	files.set(`${c.name}/main.svelte`, source);
	if (c.child) files.set(`${c.name}/Child.svelte`, c.child);
	const options = `compileOptions: { runes: ${c.runes !== false} }`;
	if (!c.html) return writeTest(c, 'template-names', code ? 'compile-error' : 'compile', [options, ...(code ? [`error: { code: '${code}' }`] : [])]);
	if (code) throw new Error(`${c.name}: ${code}`);
	/** The text of the declaration that a reference denotes, or null. @param {string} label */
	const denoted = (label) => {
		const found = r.scopes.references.filter((/** @type {any} */ x) => x.span.start === at.get(label));
		if (!at.has(label) || new Set(found.map(q)).size !== 1) throw new Error(`${c.name}: the model has ${found.length} references at ${label}`);
		if (found[0].target === 'unresolved') return null;
		const text = decls.get(found[0].at.start);
		if (text === undefined) throw new Error(`${c.name}: ${label} denotes an unmarked declaration: ${q(found[0])}`);
		return text;
	};
	const html = c.html.replace(/\{\{(typeof )?([\w-]+)\}\}/g, (_, type, label) => {
		const v = denoted(label);
		if (v === null) return 'undefined';
		if (v === '(snippet)') return 'function';
		return type ? 'string' : v;
	});
	writeTest(c, 'template-names', 'runtime', [...(c.modes ? [`modes: ${q(c.modes)}`] : []), options, `html: ${q(html)}`]);
});

const entries = (/** @type {Record<string, string>} */ o) => Object.entries(o);
const built = exporters.map((c) => {
	const values = entries(c.module).map(([n, e]) => `\tconst ${n} = ${e};\n`).join('');
	const child = `<script module>\n${values}\texport { ${c.exports} };\n</script>\n\n${c.more ? `${c.more}\n\n` : ''}${c.snippets}\n`;
	const names = Object.keys(c.steps[0]);
	const imports = c.imports.map(([x, l]) => (x === l ? x : `${x} as ${l}`)).join(', ');
	const main = `<script>\n\timport { ${imports} } from './Child.svelte';\n${entries(c.steps[0]).map(([n, e]) => `\tlet ${n} = $state.raw(${e});\n`).join('')}\texport function set(next) {\n\t\t({ ${names.join(', ')} } = next);\n\t}\n</script>\n\n${c.template}\n`;
	return { child, main };
});
const childOuts = model('template-names', exporters.map((c, k) => inputOf(c.name, built[k].child, c.runes !== false)));
const rendered = model('exported-snippet', exporters.map((c, k) => ({
	exporter: inputOf(c.name, built[k].child, c.runes !== false),
	values: entries(c.module),
	importer: inputOf(c.name, built[k].main, true).component.fragment,
	links: c.imports,
	steps: c.steps.map(entries)
})));
exporters.forEach((c, k) => {
	const code = codeOf(c.name, childOuts[k], c.runes !== false);
	const r = rendered[k];
	if (code || r.error) throw new Error(`${c.name}: ${code ?? r.error}`);
	if (!r.distinctIds) throw new Error(`${c.name}: the hypothesis distinctIds does not hold`);
	const html = r.steps.map((/** @type {any} */ s) => {
		if (s.html === undefined) throw new Error(`${c.name}: ${q(s)}`);
		return s.html;
	});
	files.set(`${c.name}/Child.svelte`, built[k].child);
	files.set(`${c.name}/main.svelte`, built[k].main);
	const steps = c.steps.slice(1).map((s, i) => `\t\tflushSync(() => instance.set({ ${entries(s).map(([n, e]) => `${n}: ${e}`).join(', ')} }));\n\t\tassert.htmlEqual(target.innerHTML, ${q(html[i + 1])});\n`);
	writeTest({ ...c, spec: ['snippet.export.valid'], description: `Another component renders ${c.description}` }, 'exported-snippet', 'runtime', [
		`html: ${q(html[0])}`,
		`test({ assert, target, instance, flushSync }) {\n${steps.join('')}\t}`
	]);
});

// ---- the files -----------------------------------------------------------------------------------
if (check) {
	const present = new Set(
		fs.existsSync(OUT)
			? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
			: []
	);
	/** @type {string[]} */
	const problems = [];
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length + exporters.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(JSON.stringify({ tests: cases.length + exporters.length, ...stats }, null, 1));
}
