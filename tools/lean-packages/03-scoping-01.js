#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-03-scoping-01) for the scope tree of a
 * component (sec-scopes, sec-template-declarations) from the Lean model of the static semantics
 * (formal/lean/SvelteStatic, `svelte-model scopes`, the function that the theorems of the modules
 * Pkg03Scoping01*.lean are about).
 *
 * A case is a source text in which declarations and references are marked:
 *
 *   «name=text»     a declaration of `name`; `text` is what the name denotes, as it is shown;
 *   ‹label|name›    a reference of `name`, shown at `{{label}}` in the expected HTML or log.
 *
 * Several constructs declare one name with different texts. The model says which declaration each
 * marked reference denotes; the expected output is the text of that declaration, so the script
 * contains no expectation of its own about scopes. `{{typeof label}}` is `undefined` when the
 * reference denotes nothing, and otherwise the type of the declared value (`function` for a text
 * in parentheses, which is a snippet, function or class, and `string` for any other text). When
 * the model reports an early error, the test is a `compile-error` test with its code.
 *
 * - matrix-<outer>-<construct>: a name that the module script, an import of the instance script,
 *   the instance script (constant or state) or nothing declares outside, and a construct of the
 *   template inside (scope.fragment, scope.each, scope.await, scope.snippet, scope.shadowing,
 *   scope.expr.scope);
 * - scripts-*: the scripts (scope.module-scope, scope.instance-scope, scope.import-hoisting);
 * - snippet-*: snippet blocks of the root fragment (scope.top-level-snippet-dollar,
 *   scope.top-level-snippet-shadows-module);
 * - class-*: names of class expressions (scope.class-expression);
 * - expr-*: the places of expressions (scope.expr.scope);
 * - name-*: the names of start tags that are references (scope.expr.scope);
 * - element-snippet, component-let: other fragments with declarations (scope.fragment);
 * - duplicate-*: declarations in one scope (scope.snippet).
 *
 * The component of the input is the abstract syntax that the model constructs from its own parse
 * of the source text (`svelte-model ast`); the ECMAScript trees come from tools/lean-check/es.js.
 * The abstract syntax of convert.js must give the same answers. The script also checks the
 * hypotheses of the theorems that `scopes` evaluates (`DistinctDeclarations`, `Apart`,
 * `DistinctClasses`, `covered`) on every test.
 *
 * Not generated, because the reference has a defect there that a note of the specification
 * describes: a class expression whose name an outer reactive binding has; a reference to an outer
 * binding outside the `catch` branch that declares its name; a snippet block that does not refer
 * to the instance and whose name the module scope declares; a snippet block in a regular element
 * with the name of an outer binding, or whose name the server output reads outside the element; a constant read of such a name in the template. Also not
 * generated: an attribute of a regular element with the name of a binding that a declaration tag
 * in the children of the element declares; the server output evaluates it in the block of the
 * children (a defect that no note describes yet).
 *
 *   node tools/lean-packages/03-scoping-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { extInput } from '../lean-check/es.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-03-scoping-01';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

/** The module that the cases import. */
const DEP = `export const b = 'import';
export const C = { kind: 'import' };
export default 'default';
`;

/**
 * @typedef {{ name: string, source: string, html?: string, settled?: string, logs?: string[], body?: string, modes?: string[], options?: any, spec: string[], description: string, dep?: boolean, child?: string }} Case
 * `html` is the output of the first render, `settled` the DOM after promises have settled, `logs`
 * the set of the logged values (client modes), `body` the statements of a test function.
 */
/** @type {Case[]} */
const cases = [];
const add = (/** @type {Case} */ c) => cases.push(c);

// ---- matrix: an outer declaration and a construct of the template --------------------------------
/** @type {Array<{ key: string, what: string, script: string, spec: string[] }>} */
const OUTERS = [
	{ key: 'module', what: 'a constant of the module script', script: `<script module>\n\tconst «b=module» = 'module';\n</script>\n\n`, spec: ['scope.module-scope'] },
	{ key: 'import', what: 'an import of the instance script', script: `<script>\n\timport { «b=import» } from './dep.js';\n</script>\n\n`, spec: ['scope.module-scope', 'scope.import-hoisting'] },
	{ key: 'instance', what: 'a constant of the instance script', script: `<script>\n\tconst «b=instance» = 'instance';\n</script>\n\n`, spec: ['scope.instance-scope'] },
	{ key: 'state', what: 'state of the instance script', script: `<script>\n\tlet «b=state» = $state('state');\n\tconst set = () => (b = 'other');\n</script>\n\n<button onclick={set}>set</button>\n`, spec: ['scope.instance-scope'] },
	{ key: 'none', what: 'no outer declaration', script: '', spec: [] }
];

/**
 * The constructs: `[[label]]` is an expression tag with a reference of `b`, and in the HTML the
 * text that it shows; `((label))` is the same reference as an expression.
 * @type {Array<{ key: string, what: string, template: string, html?: string, settled?: string, logs?: string[], modes?: string[], spec: string[], outers?: string[] }>}
 */
const CONSTRUCTS = [
	{
		key: 'if-const',
		what: '{@const} in a branch of an if block',
		template: `{#if true}\n\t{@const «b=inner» = 'inner'}\n\t<i>[[in]]</i>\n\t{#if true}<i>[[nested]]</i>{/if}\n{:else}\n\t<i>[[else]]</i>\n{/if}\n{#if false}{@const «b=other» = 'other'}[[no]]{:else}<i>[[sibling]]</i>{/if}\n<i>[[after]]</i>`,
		html: `<i>[[in]]</i><i>[[nested]]</i><i>[[sibling]]</i><i>[[after]]</i>`,
		spec: ['scope.fragment', 'scope.shadowing']
	},
	{
		key: 'if-let',
		what: 'a {let} tag in a branch of an if block',
		template: `{#if true}\n\t{let «b=inner» = 'inner'}\n\t<i>[[in]]</i>\n\t{#if true}<i>[[nested]]</i>{/if}\n{/if}\n<i>[[after]]</i>`,
		html: `<i>[[in]]</i><i>[[nested]]</i><i>[[after]]</i>`,
		spec: ['scope.fragment', 'scope.shadowing']
	},
	{
		key: 'element-const',
		what: 'a {const} tag in the children of an element',
		template: `<div>\n\t{const «b=inner» = 'inner'}\n\t<i>[[in]]</i><p>[[nested]]</p>\n</div>\n<i>[[after]]</i>`,
		html: `<div><i>[[in]]</i><p>[[nested]]</p></div><i>[[after]]</i>`,
		spec: ['scope.fragment', 'scope.shadowing']
	},
	{
		key: 'key-const',
		what: '{@const} in a key block',
		template: `<i>[[before]]</i>\n{#key ((key))}\n\t{@const «b=inner» = 'inner'}\n\t<p title={((attribute))}>[[in]]</p>\n{/key}\n<i>[[after]]</i>`,
		html: `<i>[[before]]</i><p title="[[attribute]]">[[in]]</p><i>[[after]]</i>`,
		spec: ['scope.fragment', 'scope.shadowing', 'scope.expr.scope']
	},
	{
		key: 'component-const',
		what: '{@const} in the content of a component',
		template: `<Child title={((attribute))}>\n\t{@const «b=inner» = 'inner'}\n\t<i>[[in]]</i>\n</Child>\n<i>[[after]]</i>`,
		html: `<p title="[[attribute]]"><i>[[in]]</i></p><i>[[after]]</i>`,
		spec: ['scope.fragment', 'scope.shadowing', 'scope.expr.scope']
	},
	{
		key: 'each-context',
		what: 'the context of an each block',
		template: `{#each [[((collection)), 'item']] as [outer, «b=item»]}\n\t<i>{outer}</i><i>[[body]]</i>\n\t{#if true}<i>[[nested]]</i>{/if}\n{:else}\n\t<i>[[else]]</i>\n{/each}\n<i>[[after]]</i>`,
		html: `<i>[[collection]]</i><i>[[body]]</i><i>[[nested]]</i><i>[[after]]</i>`,
		spec: ['scope.each', 'scope.shadowing']
	},
	{
		key: 'each-else',
		what: 'the context of an each block without items',
		template: `{#each [] as «b=item»}\n\t<i>[[body]]</i>\n{:else}\n\t<i>[[else]]</i>\n{/each}`,
		html: `<i>[[else]]</i>`,
		spec: ['scope.each']
	},
	{
		key: 'each-index',
		what: 'the index of an each block',
		template: `{#each [((collection))] as outer, «b=0»}\n\t<i>{outer}</i><i>[[body]]</i>\n{/each}\n<i>[[after]]</i>`,
		html: `<i>[[collection]]</i><i>[[body]]</i><i>[[after]]</i>`,
		spec: ['scope.each', 'scope.shadowing']
	},
	{
		key: 'each-body',
		what: '{@const} at the top level of the body of an each block',
		template: `{#each [((collection))] as outer}\n\t{@const «b=inner» = 'inner'}\n\t<i>{outer}</i><i>[[body]]</i>\n{:else}\n\t<i>[[else]]</i>\n{/each}\n<i>[[after]]</i>`,
		html: `<i>[[collection]]</i><i>[[body]]</i><i>[[after]]</i>`,
		spec: ['scope.each', 'scope.shadowing']
	},
	{
		key: 'each-key',
		what: 'the key of an each block',
		template: `{#each ['item'] as «b=item» (console.log(((key))) ?? ((id)))}\n\t<i>[[body]]</i>\n{/each}`,
		html: `<i>[[body]]</i>`,
		logs: ['[[key]]'],
		modes: ['client'],
		spec: ['scope.each']
	},
	{
		key: 'each-default',
		what: 'a default value in the context pattern of an each block',
		template: `{#each [{ v: 'item' }] as { v: «b=item», w = ((default)) }}\n\t<i>[[body]]</i><i>{w}</i>\n{/each}`,
		html: `<i>[[body]]</i><i>[[default]]</i>`,
		spec: ['scope.each']
	},
	{
		key: 'await-then-short',
		what: '{#await e then v} with a value that is not a promise',
		template: `{#await [((awaited)), 'value'] then [outer, «b=value»]}\n\t<i>{outer}</i><i>[[then]]</i>\n\t{#if true}<i>[[nested]]</i>{/if}\n{/await}\n<i>[[after]]</i>`,
		html: `<i>[[awaited]]</i><i>[[then]]</i><i>[[nested]]</i><i>[[after]]</i>`,
		spec: ['scope.await', 'scope.shadowing']
	},
	{
		key: 'await-then-const',
		what: '{@const} at the top level of the then branch of an await block',
		template: `{#await ((awaited)) then outer}\n\t{@const «b=inner» = 'inner'}\n\t<i>{outer}</i><i>[[then]]</i>\n{/await}\n<i>[[after]]</i>`,
		html: `<i>[[awaited]]</i><i>[[then]]</i><i>[[after]]</i>`,
		spec: ['scope.await', 'scope.fragment', 'scope.shadowing']
	},
	{
		key: 'await-pattern-default',
		what: 'a default value in the pattern of a then clause',
		template: `{#await { v: 'value' } then { v: «b=value», w = ((default)) }}\n\t<i>[[then]]</i><i>{w}</i>\n{/await}`,
		html: `<i>[[then]]</i><i>[[default]]</i>`,
		spec: ['scope.await', 'scope.expr.scope']
	},
	{
		key: 'await-pending',
		what: 'the pending branch and the then branch of an await block',
		template: `{#await Promise.resolve('value')}\n\t<i>[[pending]]</i>\n{:then «b=value»}\n\t<b>[[then]]</b>\n{/await}\n<i>[[after]]</i>`,
		html: `<i>[[pending]]</i><i>[[after]]</i>`,
		settled: `<b>[[then]]</b><i>[[after]]</i>`,
		modes: ['client'],
		spec: ['scope.await', 'scope.shadowing']
	},
	{
		key: 'await-catch-other',
		what: 'the catch branch of an await block whose then clause declares the name',
		template: `{#await Promise.reject('error')}\n\t<i>[[pending]]</i>\n{:then «b=value»}\n\t<b>[[then]]</b>\n{:catch e}\n\t<b>{e}</b><b>[[catch]]</b>\n{/await}\n<i>[[after]]</i>`,
		html: `<i>[[pending]]</i><i>[[after]]</i>`,
		settled: `<b>error</b><b>[[catch]]</b><i>[[after]]</i>`,
		modes: ['client'],
		spec: ['scope.await']
	},
	{
		key: 'await-catch',
		what: 'the error of an await block',
		template: `{#await Promise.reject('error')}\n\t<i>pending</i>\n{:then «b=value»}\n\t<b>[[then]]</b>\n{:catch «b=error»}\n\t<b>[[catch]]</b>{#if true}<b>[[nested]]</b>{/if}\n{/await}`,
		html: `<i>pending</i>`,
		settled: `<b>[[catch]]</b><b>[[nested]]</b>`,
		modes: ['client'],
		spec: ['scope.await', 'scope.shadowing']
	},
	{
		key: 'snippet-parameter',
		what: 'a parameter of a snippet',
		template: `{#snippet row(outer, «b=argument», w = ((default)))}\n\t<i>{outer}</i><i>[[body]]</i><i>{w}</i>\n\t{#if true}<i>[[nested]]</i>{/if}\n{/snippet}\n{@render row(((outer)), 'argument')}\n<i>[[after]]</i>`,
		html: `<i>[[outer]]</i><i>[[body]]</i><i>[[default]]</i><i>[[nested]]</i><i>[[after]]</i>`,
		spec: ['scope.snippet', 'scope.shadowing', 'scope.expr.scope']
	},
	{
		key: 'snippet-body',
		what: '{@const} at the top level of the body of a snippet',
		template: `{#snippet row()}\n\t{@const «b=inner» = 'inner'}\n\t<i>[[body]]</i>\n{/snippet}\n{@render row()}\n<i>[[after]]</i>`,
		html: `<i>[[body]]</i><i>[[after]]</i>`,
		spec: ['scope.snippet', 'scope.shadowing']
	},
	{
		key: 'snippet-redeclared',
		what: 'a parameter of a snippet redeclared in a nested fragment',
		template: `{#snippet row(«b=argument»)}\n\t<i>[[body]]</i>\n\t{#if true}\n\t\t{@const «b=inner» = 'inner'}\n\t\t<i>[[nested]]</i>\n\t{/if}\n\t<i>[[body-after]]</i>\n{/snippet}\n{@render row('argument')}`,
		html: `<i>[[body]]</i><i>[[nested]]</i><i>[[body-after]]</i>`,
		spec: ['scope.snippet', 'scope.shadowing', 'scope.fragment']
	},
	{
		key: 'snippet-name',
		what: 'the name of a snippet in a nested fragment',
		template: `{#if true}\n\t{#snippet «b=(snippet)»(n)}<i>{n}{typeof ‹own|b›}</i>{/snippet}\n\t{@render ‹render|b›(1)}\n\t<i>{typeof ‹sibling|b›}</i>\n{/if}\n<i>[[after]]</i>`,
		html: `<i>1{{typeof own}}</i><i>{{typeof sibling}}</i><i>[[after]]</i>`,
		spec: ['scope.snippet', 'scope.shadowing']
	},
	{
		key: 'nested',
		what: 'a chain of four scopes',
		template: `{#each ['item'] as «b=item»}\n\t<i>[[one]]</i>\n\t{#snippet row(«b=argument»)}\n\t\t<i>[[two]]</i>\n\t\t{#await 'value' then «b=value»}\n\t\t\t<i>[[three]]</i>\n\t\t\t<i>{['param'].map((«b=param») => ((four)))[0]}</i>\n\t\t{/await}\n\t{/snippet}\n\t{@render row('argument')}\n\t<i>[[five]]</i>\n{/each}\n<i>[[after]]</i>`,
		html: `<i>[[one]]</i><i>[[two]]</i><i>[[three]]</i><i>[[four]]</i><i>[[five]]</i><i>[[after]]</i>`,
		spec: ['scope.shadowing', 'scope.fragment', 'scope.expr.scope']
	}
];

for (const outer of OUTERS)
	for (const c of CONSTRUCTS) {
		const none = outer.key === 'none';
		const ref = (/** @type {string} */ l) => (none ? `typeof ‹${l}|b›` : `‹${l}|b›`);
		const src = (/** @type {string} */ t) => t.replace(/\[\[([\w-]+)\]\]/g, (_, l) => `{${ref(l)}}`).replace(/\(\(([\w-]+)\)\)/g, (_, l) => ref(l));
		const out = (/** @type {string | undefined} */ t) => t?.replace(/\[\[([\w-]+)\]\]/g, (_, l) => (none ? `{{typeof ${l}}}` : `{{${l}}}`));
		const button = outer.key === 'state' ? '<button>set</button>' : '';
		const child = c.template.includes('<Child');
		let script = outer.script;
		if (child) script = script.includes('<script>') ? script.replace('<script>', `<script>\n\timport Child from './Child.svelte';`) : `${script}<script>\n\timport Child from './Child.svelte';\n</script>\n\n`;
		add({
			name: `matrix-${outer.key}-${c.key}`,
			source: `${script}${src(c.template)}\n`,
			html: button + out(c.html),
			settled: c.settled && button + out(c.settled),
			logs: c.logs?.map((l) => /** @type {string} */ (out(l))),
			modes: c.modes,
			options: { runes: true },
			spec: [...new Set([...c.spec, ...outer.spec])],
			description: `${c.what}, with ${outer.what}`,
			dep: outer.key === 'import',
			child: child ? `<script>\n\tlet { title, children } = $props();\n</script>\n\n<p {title}>{@render children()}</p>\n` : undefined
		});
	}

// ---- scripts -------------------------------------------------------------------------------------
add({
	name: 'scripts-module-visible',
	source: `<script module>\n\tconst «b=module» = 'module';\n\tfunction read() {\n\t\treturn ‹module|b›;\n\t}\n</script>\n\n<script>\n\tconst r = () => ‹instance|b›;\n</script>\n\n<i>{read()}</i><i>{r()}</i><i>{‹template|b›}</i>\n`,
	html: '<i>{{module}}</i><i>{{instance}}</i><i>{{template}}</i>',
	spec: ['scope.module-scope'],
	description: 'a binding of the module script in the three parts of the component'
});
add({
	name: 'scripts-instance-not-in-module',
	source: `<script module>\n\tconst read = () => typeof ‹module|b›;\n</script>\n\n<script>\n\tconst «b=instance» = 'instance';\n\tconst r = () => ‹instance|b›;\n</script>\n\n<i>{read()}</i><i>{r()}</i><i>{‹template|b›}</i>\n`,
	html: '<i>{{typeof module}}</i><i>{{instance}}</i><i>{{template}}</i>',
	spec: ['scope.instance-scope'],
	description: 'a binding of the instance script is not visible in the module script'
});
for (const [key, decl, what] of [
	['let', `let «b=instance» = 'instance';`, 'a let declaration'],
	['var', `var «b=instance» = 'instance';`, 'a var declaration'],
	['state', `let «b=instance» = $state('instance');\n\tconst set = () => (b = '');`, 'state'],
	['pattern', `const { x: [«b=instance»] } = { x: ['instance'] };`, 'a destructuring declaration']
])
	add({
		name: `scripts-instance-shadows-${key}`,
		source: `<script module>\n\tconst «b=module» = 'module';\n\tconst read = () => ‹module|b›;\n</script>\n\n<script>\n\t${decl}\n\tconst r = () => ‹instance|b›;\n</script>\n\n<i>{read()}</i><i>{r()}</i><i>{‹template|b›}</i>\n`,
		html: '<i>{{module}}</i><i>{{instance}}</i><i>{{template}}</i>',
		options: { runes: true },
		spec: ['scope.instance-scope', 'scope.module-scope'],
		description: `${what} of the instance script with the name of a binding of the module script`
	});
/** The forms of the declarations of a script that the matrix does not have; every value is a function. */
const FORMS = [
	['function', `function «b=(function)»() {}`, 'a function declaration'],
	['class', `class «b=(class)» {}`, 'a class declaration'],
	['let', `let «b=(let)» = () => {};`, 'a let declaration'],
	['var', `var «b=(var)» = () => {};`, 'a var declaration'],
	['second', `const other = 1, «b=(second)» = () => {};`, 'the second declarator of a declaration'],
	['default', `const { a: [«b=(default)» = () => {}] } = { a: [] };`, 'a pattern with a default value']
];
for (const [key, decl, what] of FORMS) {
	add({
		name: `scripts-module-form-${key}`,
		source: `<script module>\n\t${decl}\n\tconst read = () => typeof ‹module|b›;\n</script>\n\n<script>\n\tconst r = () => typeof ‹instance|b›;\n</script>\n\n<i>{read()}</i><i>{r()}</i><i>{typeof ‹template|b›}</i>\n`,
		html: '<i>{{typeof module}}</i><i>{{typeof instance}}</i><i>{{typeof template}}</i>',
		spec: ['scope.module-scope'],
		description: `${what} of the module script in the three parts of the component`
	});
	add({
		name: `scripts-instance-form-${key}`,
		source: `<script module>\n\tconst read = () => typeof ‹module|b›;\n</script>\n\n<script>\n\t${decl}\n\tconst r = () => typeof ‹instance|b›;\n</script>\n\n<i>{read()}</i><i>{r()}</i><i>{typeof ‹template|b›}</i>\n`,
		html: '<i>{{typeof module}}</i><i>{{typeof instance}}</i><i>{{typeof template}}</i>',
		spec: ['scope.instance-scope'],
		description: `${what} of the instance script in the three parts of the component`
	});
}
for (const [key, spec, name, text, what] of [
	['named', `{ «b=import» }`, 'b', '', 'a named import'],
	['alias', `{ b as «x=import» }`, 'x', '', 'a named import with another local name'],
	['default', `«x=default»`, 'x', '', 'a default import'],
	['namespace', `* as «x=import»`, 'x', '.b', 'a namespace import']
])
	add({
		name: `scripts-import-${key}`,
		source: `<script module>\n\tconst read = () => ‹module|${name}›${text};\n</script>\n\n<script>\n\timport ${spec} from './dep.js';\n\tconst r = () => ‹instance|${name}›${text};\n</script>\n\n<i>{read()}</i><i>{r()}</i><i>{‹template|${name}›${text}}</i>\n`,
		html: '<i>{{module}}</i><i>{{instance}}</i><i>{{template}}</i>',
		dep: true,
		spec: ['scope.import-hoisting', 'scope.module-scope'],
		description: `${what} of the instance script is visible in the module script`
	});
add({
	name: 'scripts-import-nested-scope',
	source: `<script module>\n\tfunction read() {\n\t\tconst r = [‹outer|b›];\n\t\t{\n\t\t\tconst «b=block» = 'block';\n\t\t\tr.push(‹block|b›);\n\t\t}\n\t\treturn r.join();\n\t}\n</script>\n\n<script>\n\timport { «b=import» } from './dep.js';\n</script>\n\n<i>{read()}</i>\n`,
	html: '<i>{{outer}},{{block}}</i>',
	dep: true,
	spec: ['scope.import-hoisting'],
	description: 'an import of the instance script and a block of the module script that declares its name'
});

// ---- snippet blocks of the root fragment ---------------------------------------------------------
add({
	name: 'scripts-exportable-snippet',
	source: `<script module>\n\tconst read = () => typeof ‹module|s›;\n</script>\n\n<script>\n\tconst r = () => typeof ‹instance|s›;\n</script>\n\n{#snippet «s=(snippet)»()}<b>s</b>{/snippet}\n\n<i>{read()}</i><i>{r()}</i><i>{typeof ‹template|s›}</i>\n`,
	html: '<i>{{typeof module}}</i><i>{{typeof instance}}</i><i>{{typeof template}}</i>',
	spec: ['scope.module-scope'],
	description: 'typeof of an exportable snippet in the module script'
});
add({
	name: 'scripts-instance-snippet',
	source: `<script module>\n\tconst read = () => typeof ‹module|s›;\n</script>\n\n<script>\n\tlet n = $state(1);\n\tconst set = () => (n = 2);\n\tconst r = () => typeof ‹instance|s›;\n</script>\n\n{#snippet «s=(snippet)»()}<button onclick={set}>{n}</button>{/snippet}\n\n<i>{read()}</i><i>{r()}</i><i>{typeof ‹template|s›}</i>\n`,
	html: '<i>{{typeof module}}</i><i>{{typeof instance}}</i><i>{{typeof template}}</i>',
	spec: ['scope.module-scope'],
	description: 'typeof of a snippet that refers to the instance in the module script'
});
for (const [key, mod, ins, dep] of /** @type {Array<[string, string, string, boolean]>} */ ([
	['module', `const «s=module» = 'module';\n\t`, '', false],
	['import', '', `import { b as «s=import» } from './dep.js';\n\t`, true]
]))
	add({
		name: `snippet-shadows-${key}`,
		source: `<script module>\n\t${mod}const read = () => typeof ‹module|s›;\n</script>\n\n<script>\n\t${ins}let n = $state(1);\n\tconst set = () => (n = 2);\n\tconst r = () => typeof ‹instance|s›;\n</script>\n\n{#snippet «s=(snippet)»()}<button onclick={set}>{n}</button>{/snippet}\n\n<i>{read()}</i><i>{r()}</i>{@render ‹render|s›()}{#if true}<i>{((v) => typeof v)(‹nested|s›)}</i>{/if}\n`,
		html: '<i>{{typeof module}}</i><i>{{typeof instance}}</i><button>1</button><i>{{typeof nested}}</i>',
		dep,
		spec: ['scope.top-level-snippet-shadows-module', 'scope.module-scope'],
		description: `a snippet with the name of ${key === 'module' ? 'a binding of the module script' : 'an import'}`
	});
add({
	name: 'snippet-dollar-store',
	source: `<script>\n\timport { writable } from 'svelte/store';\n\tconst t = writable(1);\n\tconst r = () => $t;\n</script>\n\n{#snippet «$t=(snippet)»()}<b>s</b>{/snippet}\n\n<i>{r()}</i>\n`,
	html: '',
	spec: ['scope.top-level-snippet-dollar'],
	description: 'a snippet with the name of a store subscription of the instance script'
});
add({
	name: 'snippet-dollar-store-template-only',
	source: `<script>\n\timport { writable } from 'svelte/store';\n\tconst t = writable(1);\n</script>\n\n{#snippet «$t=(snippet)»()}<b>s</b>{/snippet}\n\n{@render ‹render|$t›()}<i>{typeof ‹template|$t›}</i>\n`,
	html: '<b>s</b><i>{{typeof template}}</i>',
	spec: ['scope.top-level-snippet-dollar'],
	description: 'a snippet named like a store subscription that only the template refers to'
});
add({
	name: 'snippet-dollar-no-store',
	source: `{#snippet «$t=(snippet)»()}<b>s</b>{/snippet}\n\n{@render ‹render|$t›()}{#if true}<i>{typeof ‹nested|$t›}</i>{/if}\n`,
	html: '<b>s</b><i>{{typeof nested}}</i>',
	spec: ['scope.top-level-snippet-dollar'],
	description: 'a snippet whose name starts with $, in the template'
});
add({
	name: 'snippet-dollar-undeclared-store',
	source: `<script>\n\tconst r = () => typeof $t;\n</script>\n\n{#snippet «$t=(snippet)»()}<b>s</b>{/snippet}\n\n<i>{r()}</i>\n`,
	html: '',
	spec: ['scope.top-level-snippet-dollar'],
	description: 'a reference in the instance script with the name of a snippet that starts with $'
});

// ---- class expressions ---------------------------------------------------------------------------
/** What a class expression named `C` contains, with references of its name. */
const CLASSES = /** @type {Array<[string, string, string, string]>} */ ([
	['method', `class «C=inner» { static kind = 'inner'; static read() { return ‹in|C›.kind; } }`, '.read()', 'a method'],
	['field', `class «C=inner» { static kind = 'inner'; static value = ‹in|C›.kind; }`, '.value', 'a static field'],
	['static-block', `class «C=inner» { static kind = 'inner'; static { this.value = ‹in|C›.kind; } }`, '.value', 'a static block'],
	['arrow', `class «C=inner» { static kind = 'inner'; static read = (v = () => ‹in|C›.kind) => v(); }`, '.read()', 'an arrow function of a field'],
	['computed-key', `class «C=inner» { static kind = 'inner'; static value = (() => ((f) => f())(() => ‹in|C›.kind))(); }`, '.value', 'a nested arrow function'],
	['heritage', `class «C=inner» extends Object.assign(class {}, { read: () => ‹in|C›.kind }) { static kind = 'inner'; }`, '.read()', 'the heritage'],
	['parameter', `class «C=inner» { static kind = 'inner'; static read(«C=parameter») { return ‹in|C›.kind; } }`, `.read({ kind: 'parameter' })`, 'a method with a parameter of that name'],
	['nested-class', `class «C=inner» { static kind = 'inner'; static read() { return class «C=nested» { static kind = 'nested'; static read() { return ‹in|C›.kind; } }.read(); } }`, '.read()', 'a class expression with the same name in the body']
]);
const CLASS_OUTERS = /** @type {Array<[string, string, string, string]>} */ ([
	['module', `<script module>\n\tconst «C=outer» = { kind: 'outer' };\n`, `</script>\n\n`, 'a constant of the module script']
]);
for (const [key, cls, use, what] of CLASSES) {
	const spec = ['scope.class-expression'];
	for (const [where, src] of /** @type {Array<[string, string]>} */ ([
		['module', `${CLASS_OUTERS[0][1]}\tconst K = ${cls};\n\tconst r = () => [K${use}, ‹out|C›.kind];\n${CLASS_OUTERS[0][2]}<i>{r()[0]}</i><i>{r()[1]}</i>\n`],
		['instance', `<script>\n\tconst «C=outer» = { kind: 'outer' };\n\tconst K = ${cls};\n\tconst r = () => [K${use}, ‹out|C›.kind];\n</script>\n\n<i>{r()[0]}</i><i>{r()[1]}</i>\n`],
		['template', `<script>\n\timport { C as «C=import» } from './dep.js';\n</script>\n\n<i>{(${cls})${use}}</i><i>{‹out|C›.kind}</i>\n`]
	]))
		add({
			name: `class-${where}-${key}`,
			source: src,
			html: '<i>{{in}}</i><i>{{out}}</i>',
			dep: where === 'template',
			spec,
			description: `the name of a class expression in ${what}, in ${where === 'template' ? 'a template expression' : `the ${where} script`}, where an outer scope declares the name`
		});
}
for (const [where, src] of /** @type {Array<[string, string]>} */ ([
	['module', `<script module>\n\tconst K = class «C=(class)» { static read() { return typeof ‹in|C›; } };\n\tconst r = () => [K.read(), typeof ‹out|C›];\n</script>\n\n<i>{r()[0]}</i><i>{r()[1]}</i>\n`],
	['instance', `<script>\n\tconst K = class «C=(class)» { static read() { return typeof ‹in|C›; } };\n\tconst r = () => [K.read(), typeof ‹out|C›];\n</script>\n\n<i>{r()[0]}</i><i>{r()[1]}</i>\n`],
	['template', `<i>{(class «C=(class)» { static read() { return typeof ‹in|C›; } }).read()}</i><i>{typeof ‹out|C›}</i>\n`]
]))
	add({
		name: `class-${where}-outside`,
		source: src,
		html: '<i>{{typeof in}}</i><i>{{typeof out}}</i>',
		spec: ['scope.class-expression'],
		description: `the name of a class expression is not visible outside it, in ${where === 'template' ? 'the template' : `the ${where} script`}`
	});

// ---- the places of expressions -------------------------------------------------------------------
const PLACES = /** @type {Array<[string, string, string, string, string[]?]>} */ ([
	['tag', `<i>{‹x|b›}</i>`, `<i>{{x}}</i>`, 'an expression tag'],
	['html', `<i>{@html ‹x|b›}</i>`, `<i>{{x}}</i>`, 'an HTML tag'],
	['attribute', `<p title={‹x|b›}></p>`, `<p title="{{x}}"></p>`, 'an attribute'],
	['attribute-quoted', `<p title="a{‹x|b›}b"></p>`, `<p title="a{{x}}b"></p>`, 'a chunk of an attribute'],
	['attribute-shorthand', `<p {...{ title: ‹x|b› }}></p>`, `<p title="{{x}}"></p>`, 'a spread attribute'],
	['class-directive', `<p class:on={‹x|b› === 'inner'}></p>`, `<p class="on"></p>`, 'a class directive'],
	['style-directive', `<p style:--v={‹x|b›}></p>`, `<p style="--v: {{x}};"></p>`, 'a style directive'],
	['const', `{#if true}{@const y = ‹x|b›}<i>{y}</i>{/if}`, `<i>{{x}}</i>`, 'the initializer of a {@const} tag'],
	['if', `{#if ‹x|b› === 'inner'}<i>yes</i>{:else}<i>no</i>{/if}`, `<i>yes</i>`, 'the test of an if block'],
	['each', `{#each [‹x|b›] as y}<i>{y}</i>{/each}`, `<i>{{x}}</i>`, 'the collection of an each block'],
	['render', `{#snippet r(y)}<i>{y}</i>{/snippet}{@render r(‹x|b›)}`, `<i>{{x}}</i>`, 'an argument of a render tag'],
	['function', `<i>{(() => { const y = ‹x|b›; return y; })()}</i>`, `<i>{{x}}</i>`, 'a function in an expression'],
	['element', `<svelte:element this={‹x|b› === 'inner' ? 'i' : 'b'}>t</svelte:element>`, `<i>t</i>`, 'the tag of svelte:element']
]);
for (const [key, use, html, what] of PLACES)
	add({
		name: `expr-${key}`,
		source: `<script>\n\tconst «b=instance» = 'instance';\n</script>\n\n{#each ['inner'] as «b=inner»}${use}{/each}\n<i>{‹after|b›}</i>\n`,
		html: `${html}<i>{{after}}</i>`,
		options: { runes: true },
		spec: ['scope.expr.scope', 'scope.each'],
		description: `${what} in the scope of its fragment`
	});
add({
	name: 'expr-component-name',
	source: `<script>\n\timport Child from './Child.svelte';\n\tconst «B=(outer)» = null;\n</script>\n\n{#each [Child] as «B=(inner)»}<‹x|B› t={typeof ‹y|B›} />{/each}\n`,
	html: '<i>{{typeof y}}</i>',
	options: { runes: true },
	child: `<script>\n\tlet { t } = $props();\n</script>\n\n<i>{t}</i>\n`,
	spec: ['scope.expr.scope', 'scope.each'],
	description: 'the name of a component element in the scope of its fragment'
});

// the names of start tags that are references (sec-resolvebinding)
/** @type {Array<{ key: string, name: string, outer: string, inner: string, use: string, html: string, what: string, logs?: string[], body?: string, modes?: string[], runes?: boolean }>} */
const NAMES = [
	{ key: 'attribute', name: 'title', outer: `«title=instance» = 'instance'`, inner: `['inner'] as «title=inner»`, use: `<p {‹x|title›}></p>`, html: `<p title="{{x}}"></p>`, what: 'a shorthand attribute' },
	{ key: 'style', name: 'color', outer: `«color=blue» = 'blue'`, inner: `['red'] as «color=red»`, use: `<p style:‹x|color›></p>`, html: `<p style="color: {{x}};"></p>`, what: 'a shorthand style directive' },
	{ key: 'class', name: 'on', outer: `«on=» = ''`, inner: `[true] as «on=on»`, use: `<p class:‹x|on›></p>`, html: `<p class="{{x}}"></p>`, what: 'a shorthand class directive' },
	{ key: 'bind', name: 'value', outer: `«value=instance» = 'instance'`, inner: `['inner'] as «value=inner»`, use: `<input bind:‹x|value› />`, html: `<input>`, what: 'a shorthand bind directive', modes: ['client'], runes: false, body: `assert.equal(target.querySelector('input').value, '{{x}}');` },
	{ key: 'use', name: 'act', outer: `«act=instance» = () => console.log('instance')`, inner: `[() => console.log('inner')] as «act=inner»`, use: `<p use:‹x|act›></p>`, html: `<p></p>`, what: 'the name of a use directive', modes: ['client'], logs: ['{{x}}'] },
	{ key: 'use-member', name: 'o', outer: `«o=instance» = { act: () => console.log('instance') }`, inner: `[{ act: () => console.log('inner') }] as «o=inner»`, use: `<p use:‹x|o›.act></p>`, html: `<p></p>`, what: 'the first segment of the name of a use directive', modes: ['client'], logs: ['{{x}}'] }
];
for (const n of NAMES)
	add({
		name: `name-${n.key}`,
		source: `<script>\n\tconst ${n.outer};\n</script>\n\n{#each ${n.inner}}${n.use}{/each}\n${n.logs ? '' : `<i>{‹after|${n.name}›}</i>\n`}`,
		html: `${n.html}${n.logs ? '' : '<i>{{after}}</i>'}`,
		logs: n.logs,
		body: n.body,
		modes: n.modes,
		options: { runes: n.runes ?? true },
		spec: ['scope.expr.scope', 'scope.each'],
		description: `${n.what} in the scope of its fragment`
	});
for (const [dir, what] of [['in', 'an in directive'], ['transition', 'a transition directive']])
	add({
		name: `name-${dir}`,
		source: `<script>\n\tlet show = $state(false);\n\tconst «t=instance» = () => (console.log('instance'), { duration: 0 });\n\tconst open = () => (show = true);\n</script>\n\n<button onclick={open}>open</button>\n{#each [() => (console.log('inner'), { duration: 0 })] as «t=inner»}{#if show}<p ${dir}:‹x|t›>p</p>{/if}{/each}\n`,
		html: '<button>open</button>',
		modes: ['client'],
		body: `flushSync(() => target.querySelector('button').click());\n\t\tassert.deepEqual([...new Set(logs)], ['{{x}}']);`,
		options: { runes: true },
		spec: ['scope.expr.scope', 'scope.each'],
		description: `the name of ${what} in the scope of its fragment`
	});

// ---- other fragments -----------------------------------------------------------------------------
add({
	name: 'element-snippet',
	source: `<div>\n\t{#snippet «b=(snippet)»()}<b>s</b>{/snippet}\n\t<i>{typeof ‹in|b›}</i>{#if true}<i>{typeof ‹nested|b›}</i>{/if}{@render ‹render|b›()}\n</div>\n<i>{typeof ‹after|b›}</i>\n`,
	html: '<div><i>{{typeof in}}</i><i>{{typeof nested}}</i><b>s</b></div><i>{{typeof after}}</i>',
	modes: ['client'],
	spec: ['scope.fragment', 'scope.snippet'],
	description: 'the name of a snippet in the children of an element is not visible outside the element'
});
add({
	name: 'component-let',
	source: `<script>\n\timport Child from './Child.svelte';\n\tconst «b=instance» = 'instance';\n</script>\n\n<Child let:«b=item» t={‹attribute|b›}><i>{‹in|b›}</i>{#if true}<i>{‹nested|b›}</i>{/if}</Child>\n<i>{‹after|b›}</i>\n`,
	html: '<p title="{{attribute}}"><i>{{in}}</i><i>{{nested}}</i></p><i>{{after}}</i>',
	child: `<script>\n\texport let t;\n</script>\n\n<p title={t}><slot b="item" /></p>\n`,
	options: { runes: false },
	spec: ['scope.fragment', 'scope.shadowing', 'scope.expr.scope'],
	description: 'the binding of a let directive in the content of a component'
});

// ---- duplicates ----------------------------------------------------------------------------------
for (const [key, params, body, what] of [
	['const', 'b', `{@const b = 1}<i>{b}</i>`, 'a {@const} tag'],
	['pattern', '{ a: [b] }', `{@const { b } = {}}<i>{b}</i>`, 'a {@const} tag, both in patterns'],
	['snippet', 'b', `{#snippet b()}t{/snippet}{@render b()}`, 'a snippet block'],
	['const-nested', 'b', `{#if true}{@const b = 1}<i>{b}</i>{/if}`, 'a {@const} tag in a nested fragment'],
	['const-element', 'b', `<p>{#key 1}{@const b = 1}<i>{b}</i>{/key}</p>`, 'a {@const} tag in a key block of an element'],
	['each-nested', 'b', `{#each [1] as b}<i>{b}</i>{/each}`, 'the context of an each block']
])
	add({
		name: `duplicate-snippet-${key}`,
		source: `{#snippet s(${params})}${body}{/snippet}\n`,
		html: '',
		options: { runes: true },
		spec: ['scope.snippet'],
		description: `a parameter of a snippet and ${what} with the same name in its body`
	});

// ---- the model -----------------------------------------------------------------------------------
/**
 * Remove the marks of a case: the source text, the declarations and the references with their
 * positions in code points.
 * @param {string} text
 */
function unmark(text) {
	let out = '';
	/** @type {Map<number, { name: string, text: string }>} */
	const decls = new Map();
	/** @type {Map<string, { name: string, at: number }>} */
	const refs = new Map();
	let last = 0;
	for (const m of text.matchAll(/«([\w$]+)=([^»]*)»|‹([\w-]+)\|([\w$]+)›/g)) {
		out += text.slice(last, m.index);
		last = m.index + m[0].length;
		if (m[1]) {
			decls.set(out.length, { name: m[1], text: m[2] });
			out += m[1];
		} else {
			if (refs.has(m[3])) throw new Error(`label ${m[3]} twice`);
			refs.set(m[3], { name: m[4], at: out.length });
			out += m[4];
		}
	}
	out += text.slice(last);
	if (/[^\x00-\x7f]/.test(out)) throw new Error('a source text is not ASCII');
	return { source: out, decls, refs };
}

const marked = cases.map((c) => unmark(c.source));
const inputs = cases.map((c, k) => extInput(convert(marked[k].source, c.options ?? {}), marked[k].source));
const parsed = await runAst(
	cases.map((c, k) => astItem(marked[k].source, { fragments: inputs[k].syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);

/** The ECMAScript fragments of an abstract syntax. @param {any} v @param {any[]} out */
function jsFragments(v, out = []) {
	if (Array.isArray(v)) v.forEach((x) => jsFragments(x, out));
	else if (v && typeof v === 'object') {
		if (typeof v.kind === 'string' && v.span && typeof v.text === 'string') out.push(v);
		else Object.values(v).forEach((x) => jsFragments(x, out));
	}
	return out;
}

/**
 * The input with the abstract syntax of the model: where one of its fragments includes the
 * parentheses or the white space around the fragment of convert.js, the answers of the oracles
 * and the group of syntax trees are those of that fragment.
 * @param {any} input @param {any} component
 */
function rekey(input, component) {
	const same = (/** @type {any} */ a, /** @type {any} */ b) => a.start === b.start && a.stop === b.stop;
	const fragments = [...input.syntax.fragments];
	const bound = [...input.static.bound];
	const es = input.es.map((/** @type {any} */ g) => ({ ...g }));
	for (const f of jsFragments(component)) {
		for (const table of [fragments, bound]) {
			if (table.some((e) => e.kind === f.kind && same(e.span, f.span))) continue;
			const e = table.find((e) => {
				if (e.kind !== f.kind || e.span.start < f.span.start || e.span.stop > f.span.stop) return false;
				const around = f.text.slice(0, e.span.start - f.span.start) + f.text.slice(e.span.stop - f.span.start);
				return /^[\s()]*$/.test(around);
			});
			if (!e) continue;
			table.push({ ...e, span: f.span });
			for (const g of es) if (same(g.span, e.span)) g.span = f.span;
		}
	}
	return { ...input, component, es, syntax: { ...input.syntax, fragments }, static: { ...input.static, bound } };
}

/** @param {any[]} xs */
const runScopes = (xs) => JSON.parse(execFileSync(BIN, ['scopes'], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));
const outs = runScopes(
	parsed.map((p, k) => {
		if (!p.ok) throw new Error(`${cases[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
		return rekey(inputs[k], p.component);
	})
);
const other = runScopes(inputs);

const q = (/** @type {any} */ v) => JSON.stringify(v);
/** An answer with the end of each position only: convert.js gives the name of a shorthand `style:` or `let:` directive the span of the whole directive. @param {any} r */
const places = (r) => q({ ...r, references: r.references?.map((/** @type {any} */ x) => ({ ...x, span: x.span.stop, at: x.at?.stop })) });
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const r = outs[k];
	const { source, decls, refs } = marked[k];
	if (r.error || places(r) !== places(other[k])) throw new Error(`${c.name}: ${r.error ?? `the abstract syntax of convert.js gives ${q(other[k])}, that of the model ${q(r)}`}`);
	for (const [h, v] of Object.entries(r.hypotheses)) if (v !== true) throw new Error(`${c.name}: the hypothesis ${h} does not hold`);
	const errors = [...new Set(r.errors.map((/** @type {any} */ e) => e.code))];
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);

	/** The text that the declaration of a reference has; null when the reference denotes nothing. */
	const denoted = (/** @type {string} */ label) => {
		const ref = refs.get(label);
		if (!ref) throw new Error(`${c.name}: no reference ${label}`);
		const found = r.references.filter((/** @type {any} */ x) => x.span.start === ref.at && x.name === ref.name);
		if (!found.length || new Set(found.map(q)).size !== 1) throw new Error(`${c.name}: the model has ${found.length} references at ${label}`);
		if (found[0].target === 'unresolved') return null;
		const d = decls.get(found[0].at.start);
		if (!d || d.name !== found[0].declared) throw new Error(`${c.name}: ${label} denotes an unmarked declaration: ${q(found[0])}`);
		return d.text;
	};
	const fill = (/** @type {string} */ t) =>
		t.replace(/\{\{(typeof )?([\w-]+)\}\}/g, (_, type, label) => {
			const v = denoted(label);
			if (type) return v === null ? 'undefined' : v.startsWith('(') ? 'function' : v === '0' ? 'number' : 'string';
			if (v === null) throw new Error(`${c.name}: ${label} denotes nothing`);
			return v;
		});

	const head =
		`// Generated by tools/lean-packages/03-scoping-01.js from the Lean model of the static semantics\n` +
		`// (formal/lean/SvelteStatic, Annex D, \`scopes\`). Do not edit: regenerate.\n` +
		`import { defineTest } from '#harness';\n\n`;
	const options = c.options ? `\tcompileOptions: ${q(c.options)},\n` : '';
	let body;
	if (errors.length) {
		body = `\tkind: 'compile-error',\n${options}\terror: { code: '${errors[0]}' }\n`;
	} else if (!c.html) {
		body = `\tkind: 'compile'${options ? ',\n' + options.replace(/,\n$/, '') : ''}\n`;
	} else {
		const html = fill(c.html);
		const test = c.settled
			? `,\n\tasync test({ assert, target, tick }) {\n\t\tfor (let k = 0; k < 4; k++) await tick();\n\t\tassert.htmlEqual(target.innerHTML, ${q(fill(c.settled))});\n\t}`
			: c.body
				? `,\n\ttest({ assert, target${c.body.includes('logs') ? ', logs' : ''}${c.body.includes('flushSync') ? ', flushSync' : ''} }) {\n\t\t${fill(c.body)}\n\t}`
			: c.logs
				? `,\n\ttest({ assert, logs }) {\n\t\tassert.deepEqual([...new Set(logs)], ${q(c.logs.map(fill))});\n\t}`
				: '';
		body = `\tkind: 'runtime',\n${c.modes ? `\tmodes: ${q(c.modes)},\n` : ''}${options}\thtml: ${q(html)}${test}\n`;
	}
	const kind = errors[0] ?? (c.html ? 'runtime' : 'compile');
	stats[kind] = (stats[kind] ?? 0) + 1;
	files.set(`${c.name}/main.svelte`, source);
	if (c.dep) files.set(`${c.name}/dep.js`, DEP);
	if (c.child) files.set(`${c.name}/Child.svelte`, c.child);
	files.set(`${c.name}/test.js`, `${head}export default defineTest({\n\tspec: ${q(c.spec)},\n\tdescription: ${q(`${c.description} (generated from the Lean model)`)},\n${body}});\n`);
});

// ---- the files -----------------------------------------------------------------------------------
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');
if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: cases.length, ...stats }, null, 1));
}
