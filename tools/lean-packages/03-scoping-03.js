#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-03-scoping-03) for the early errors of
 * assignments (sec-assignments-early-errors) from the Lean model `svelte-model check-assignments`
 * (formal/lean/SvelteStatic/Pkg03Scoping03*.lean), the function that the theorems of the package are
 * about.
 *
 * A case is a source text of a component or of a Svelte module. The model says whether it has an
 * error and which one: a case with one error code is a `compile-error` test with that code, and a
 * case without an error a `compile` test, so the script contains no expectation of its own:
 *
 * - const-*, import-*: assignments to every form of constant and to imports (scope.assign.const,
 *   scope.assign.import), with the operators, places and nested scopes varied over the forms;
 * - place-*: an assignment to a constant in each place of the template that can have an expression;
 * - bind-*: `bind:` directives with the same bindings (scope.assign.binding-const);
 * - each-*, snippet-*, id-*: each items, snippet parameters and `$props.id()`;
 * - pattern-*: names at the places of a destructuring target (scope.assign.patterns);
 * - allowed-*: what must be accepted (scope.assign.allowed); many assignments in one test, because
 *   any rejection fails it.
 *
 * The syntax trees are those of `svelte/compiler` `parse`: only the parser is taken from the
 * reference, and the diagnostics are those of the model.
 *
 * Not generated:
 *
 * - each items, snippet parameters and `$props.id()` as names of a destructuring target or as the
 *   head of a `for`-`in` or `for`-`of` statement: the reference accepts them, a defect of Annex F
 *   (sec-annex-f-assign-patterns) that the tests 03-scoping/assign-each-item-pattern,
 *   assign-each-item-for-of, assign-props-id-destructure, assign-snippet-param-pattern and
 *   assign-snippet-param-for-in record;
 * - constants that are assigned only inside a rest element, a destructuring default or the head of
 *   a `for`-`in` or `for`-`of` statement: the error is implementation-defined;
 * - assignments in the pattern of an each block or of a `{:then}` or `{:catch}` clause, which the
 *   reference does not analyze (sec-annex-f-block-pattern-unchecked);
 * - assignments in a default value of a parameter of the setter of a `bind:` directive, and to a
 *   parameter of a setter without a block body that has the name of a constant, an each item or a
 *   snippet parameter: the reference analyzes the body alone, in the scope of the element
 *   (`visitors/BindDirective.js`), so it accepts the former and rejects the latter.
 *
 *   node tools/lean-packages/03-scoping-03.js [--check]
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
const KEY = '90-formal-pkg-03-scoping-03';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

// ---- the cases ---------------------------------------------------------------------------------

/** @typedef {{ name: string, spec: string[], source: string, description: string, module?: boolean, options?: { runes: boolean } }} Case */
/** @type {Case[]} */
const cases = [];
const RUNES = { runes: true };
const LEGACY = { runes: false };

/**
 * Adds a group of cases: [key, source text, description, options?].
 * @param {string} prefix @param {string[]} spec
 * @param {Array<[string, string, string, any?]>} rows @param {{ module?: boolean }} [more]
 */
function group(prefix, spec, rows, more = {}) {
	for (const [key, source, description, options] of rows)
		cases.push({ name: `${prefix}-${key}`, spec, source, description, options: options ?? (more.module ? undefined : RUNES), ...more });
}
const script = (/** @type {string} */ s, attrs = '') => `<script${attrs}>\n\t${s}\n</script>\n`;
const button = (/** @type {string} */ e) => `<button onclick={() => { ${e} }}>x</button>\n`;

const CONST = 'scope.assign.const';
const IMPORT = 'scope.assign.import';
const BINDING = 'scope.assign.binding-const';
const EACH = 'scope.assign.each-item';
const SNIPPET = 'scope.assign.snippet-param';
const ID = 'scope.assign.props-id';
const PATTERNS = 'scope.assign.patterns';
const ALLOWED = 'scope.assign.allowed';

group('const', [CONST], [
	['script', script('const a = 1;\n\tfunction f() {\n\t\ta = 2;\n\t}'), 'a constant of the instance script'],
	['script-template', `${script('const a = $state(1);')}\n${button('a += 1;')}`, 'a constant of the instance script, in the template'],
	['script-module', `${script('const a = 1;', ' module')}\n${script('a++;')}`, 'a constant of the module script, in the instance script'],
	['script-pattern', script('const { x: [a = 1] } = { x: [] };\n\t--a;'), 'a constant that a pattern declares'],
	['function', script('function f() {\n\t\tconst a = 1;\n\t\treturn () => a--;\n\t}'), 'a constant of a function of the script'],
	['function-template', button('const a = 1; if (a) { a ??= 2; }'), 'a constant of a function of the template'],
	['static-block', script('class A {\n\t\tstatic {\n\t\t\tconst a = 1;\n\t\t\ta = 2;\n\t\t}\n\t}'), 'a constant of a class static block'],
	['inner', script('let a = 1;\n\tfunction f() {\n\t\tconst a = 1;\n\t\ta = 2;\n\t}'), 'a constant that shadows a variable'],
	['declaration-tag', `{#if true}{const a = 1}${button('a = 2;')}{/if}\n`, 'a {const} declaration tag'],
	['const-tag', `{#if true}{@const { a } = { a: 1 }}${button('a **= 2;')}{/if}\n`, 'a name of the pattern of a {@const} tag'],
	['each-index', `{#each [1] as _, a}${button('++a;')}{/each}\n`, 'an each block index'],
	['each-index-legacy', `{#each [1] as _, a}${button('a = 2;')}{/each}\n`, 'an each block index in legacy mode', LEGACY],
	['then', `{#await 1 then [a]}${button('a &&= 2;')}{/await}\n`, 'a name of the pattern of a {:then} clause'],
	['catch', `{#await 1}{:catch a}${button('a ||= 2;')}{/await}\n`, 'the error of a {:catch} clause'],
	['let', `<Foo let:a>${button('a = 2;')}</Foo>\n`, 'a let: directive', LEGACY],
	['let-value', `<Foo let:x={{ a }}>${button('a++;')}</Foo>\n`, 'a name of the value of a let: directive', LEGACY],
	['let-tag', '<Foo><p slot="s" onclick={() => (a = 2)} let:a>x</p></Foo>\n', 'a let: directive of an element, in its own start tag', LEGACY],
	['ts', script('const a = 1;\n\t(a as any) = 2;', ' lang="ts"'), 'a target with an as expression'],
	['for-of', script('function f() {\n\t\tfor (const a of [1]) a = 2;\n\t}'), 'a constant of the head of a for-of statement, in its body'],
	['for', script('function f() {\n\t\tfor (const a = 1; ; ) a++;\n\t}'), 'a constant of the head of a for statement, in its body'],
	['switch', script('function f(x) {\n\t\tswitch (x) {\n\t\t\tcase 1:\n\t\t\t\tconst a = 1;\n\t\t\tdefault:\n\t\t\t\ta = 2;\n\t\t}\n\t}'), 'a constant of a switch statement, in another case'],
	['ts-satisfies', script('const a = 1;\n\t(a satisfies any) = 2;', ' lang="ts"'), 'a target with a satisfies expression'],
	['ts-nested', `${script('const a = 1;', ' lang="ts"')}\n${button('[a!, (<any>a)] = [1, 2];')}`, 'elements of a pattern with TypeScript wrappers']
]);
group('const', [CONST, PATTERNS], [
	['module-file', 'export const a = 1;\nexport function f() {\n\ta = 2;\n}\n', 'a constant of a Svelte module'],
	['module-file-function', 'export function f() {\n\tconst a = 1;\n\treturn () => ([, a] = [1, 2]);\n}\n', 'a constant of a function of a Svelte module, in a pattern']
], { module: true });

/** The places of the template in which an expression can be (`TagJs` of Pkg03Scoping03Places.lean):
 *  [key, description, markup around an expression]. @type {Array<[string, string, (e: string) => string]>} */
const PLACES = [
	['expression-tag', 'an expression tag', (e) => `{${e}}`],
	['html', 'an {@html} tag', (e) => `{@html ${e}}`],
	['render', 'an argument of a {@render} tag', (e) => `{#snippet s(p)}{p}{/snippet}{@render s(${e})}`],
	['const-init', 'the initializer of a {@const} tag', (e) => `{#if true}{@const c = ${e}}{c}{/if}`],
	['declaration', 'the initializer of a declaration tag', (e) => `{#if true}{let c = ${e}}{c}{/if}`],
	['if', 'the test of an if block', (e) => `{#if ${e}}x{/if}`],
	['else-if', 'the test of an {:else if} branch', (e) => `{#if false}x{:else if ${e}}y{/if}`],
	['each', 'the collection of an each block', (e) => `{#each [${e}] as c}{c}{/each}`],
	['each-key', 'the key of an each block', (e) => `{#each [1] as c (c + (${e}))}{c}{/each}`],
	['await', 'the expression of an await block', (e) => `{#await ${e} then c}{c}{/await}`],
	['key', 'the expression of a key block', (e) => `{#key ${e}}x{/key}`],
	['snippet-default', 'the default value of a snippet parameter', (e) => `{#snippet s(p = (${e}))}{p}{/snippet}`],
	['attribute', 'an attribute', (e) => `<p title={${e}}></p>`],
	['attribute-text', 'an attribute with text', (e) => `<p title="x {${e}}"></p>`],
	['spread', 'a spread attribute', (e) => `<p {...{ title: ${e} }}></p>`],
	['attach', 'an {@attach} tag', (e) => `<p {@attach () => { ${e}; }}></p>`],
	['class', 'a class: directive', (e) => `<p class:x={${e}}></p>`],
	['style', 'a style: directive with text', (e) => `<p style:width="{${e}}px"></p>`],
	['use', 'the argument of a use: directive', (e) => `<p use:x={${e}}></p>`],
	['transition', 'the parameters of a transition: directive', (e) => `<p transition:x={{ y: ${e} }}></p>`],
	['animate', 'the parameters of an animate: directive', (e) => `{#each [1] as c (c)}<p animate:x={{ y: ${e} }}></p>{/each}`],
	['bind-member', 'the expression of a bind: directive', (e) => `<input bind:value={o[${e}]} />`],
	['bind-setter', 'the setter of a bind: directive', (e) => `<input bind:value={() => 1, () => (${e})} />`],
	['component', 'a prop of a component', (e) => `<Foo x={${e}} />`],
	['element-this', 'the this attribute of <svelte:element>', (e) => `<svelte:element this={${e}}></svelte:element>`],
	['body', 'an event attribute of <svelte:body>', (e) => `<svelte:body onclick={() => (${e})} />`],
	['title', 'the title of the document', (e) => `<svelte:head><title>{${e}}</title></svelte:head>`],
	['boundary', 'the content of <svelte:boundary>', (e) => `<svelte:boundary>{${e}}</svelte:boundary>`]
];
const placeScript = (/** @type {string} */ a) => script(`import { x } from './x.js';\n\timport Foo from './Foo.svelte';\n\t${a}\n\tlet o = $state({});`);
group('place', [CONST], PLACES.map(([key, text, f]) => [key, `${placeScript('const a = $state(1);')}\n${f('a = 2')}\n`, `a constant assigned in ${text}`]));

group('import', [IMPORT], [
	['instance', script(`import { b as a } from './x.js';\n\ta = 2;`), 'a named import, in the instance script'],
	['module', script(`import a from './x.js';\n\texport function f() {\n\t\ta ??= 2;\n\t}`, ' module'), 'a default import, in the module script'],
	['template', `${script(`import * as a from './x.js';`)}\n${button('a = 2;')}`, 'a namespace import, in the template'],
	['template-legacy', `${script(`import { a } from './x.js';`, ' module')}\n${button('a--;')}`, 'a named import of the module script, in the template in legacy mode', LEGACY]
]);
group('import', [IMPORT], [
	['module-file', `import { a } from './x.js';\nexport function f(o, y) {\n\t[...o[(a = 1)]] = y;\n}\n`, 'an import of a Svelte module, assigned in the computed key of a member expression inside a rest element']
], { module: true });

group('bind', [BINDING], [
	['script', `${script('const a = $state(1);')}\n<input bind:value={a} />\n`, 'a constant of the instance script'],
	['legacy', `${script('const a = 1;')}\n<input bind:value={a} />\n`, 'a constant of the instance script in legacy mode', LEGACY],
	['shorthand', `${script('const value = $state(1);')}\n<input bind:value />\n`, 'a constant named by a directive without a value'],
	['this', `${script('const a = null;')}\n<div bind:this={a}></div>\n`, 'a constant of bind:this'],
	['this-component', `${script(`import Foo from './Foo.svelte';\n\timport { a } from './x.js';`)}\n<Foo bind:this={a} />\n`, 'an import of bind:this on a component'],
	['import', `${script(`import { a } from './x.js';`)}\n<input bind:value={a} />\n`, 'an import'],
	['component', `${script(`import Foo from './Foo.svelte';\n\tconst a = 1;`)}\n<Foo bind:x={a} />\n`, 'a constant of a component binding'],
	['ts', `${script('const a = $state(1);', ' lang="ts"')}\n<input bind:value={a as any} />\n`, 'a constant with an as expression'],
	['declaration-tag', '{#if true}{const a = $state(1)}<input bind:value={a} />{/if}\n', 'a {const} declaration tag'],
	['const-tag', '{#if true}{@const a = 1}<input bind:value={a} />{/if}\n', 'a {@const} tag'],
	['each-index', '{#each [1] as _, a}<input bind:value={a} />{/each}\n', 'an each block index'],
	['then', '{#await 1 then a}<input bind:value={a} />{/await}\n', 'the value of a {:then} clause'],
	['catch', '{#await 1}{:catch { a }}<input bind:value={a} />{/await}\n', 'a name of the pattern of a {:catch} clause'],
	['let', '<Foo let:a><input bind:value={a} /></Foo>\n', 'a let: directive', LEGACY],
	['quoted', `${script('const a = $state(1);')}\n<input bind:value="{a}" />\n`, 'a constant in quotation marks'],
	['group', `${script('const a = $state(1);')}\n<input type="radio" value="1" bind:group={a} />\n`, 'a constant of bind:group'],
	['window', `${script('const a = $state(1);')}\n<svelte:window bind:scrollY={a} />\n`, 'a constant of a binding of <svelte:window>'],
	['element', `${script('const a = $state(null);')}\n{#if a}<svelte:element this="div" bind:this={a} />{/if}\n`, 'a constant of bind:this on <svelte:element>'],
	['ts-satisfies', `${script('const a = $state(1);', ' lang="ts"')}\n<input bind:value={a satisfies any} />\n`, 'a constant with a satisfies expression']
]);

const each = (/** @type {string} */ s, pattern = 'a') => `${script('let xs = $state([{ a: 1 }]);')}\n{#each xs as ${pattern}}${s}{/each}\n`;
const eachLegacy = (/** @type {string} */ s, pattern = 'a') => `${script('let xs = [{ a: 1 }];')}\n{#each xs as ${pattern}}${s}{/each}\n`;
group('each', [EACH], [
	['assign', each(button('a = 2;')), 'an assignment to an each item'],
	['update', each(button('a++;'), '{ x: [a] }'), 'an update of a name of an each context pattern'],
	['rest', each(button('a = {};'), '{ x, ...a }'), 'an assignment to the rest name of an each context pattern'],
	['bind', each('<input bind:value={a} />'), 'a binding to an each item'],
	['bind-this', each('<div bind:this={a}></div>'), 'bind:this with an each item'],
	['bind-shorthand', each('<input bind:value />', '{ value }'), 'a binding without a value to a name of an each context pattern'],
	['nested', each(`{#if a}{#each [1] as b}${button('b; a = 2;')}{/each}{/if}`), 'an assignment in a nested each block to the item of the outer one'],
	['ts', `<script lang="ts">\n\tlet xs = $state([1]);\n</script>\n\n{#each xs as a}${button('a! += 1;')}{/each}\n`, 'an assignment to an each item with a non-null assertion'],
	['legacy', eachLegacy(`${button('a = 2; a++; [a] = [1]; ({ a } = {}); for (a of []);')}<input bind:value={a} /><div bind:this={a}></div>`), 'assignments and bindings to an each item in legacy mode', LEGACY]
]);

const snippet = (/** @type {string} */ s, params = 'a') => `{#snippet s(${params})}${s}{/snippet}\n`;
group('snippet', [SNIPPET], [
	['assign', snippet(button('a = 2;')), 'an assignment to a snippet parameter'],
	['update', snippet(button('a--;'), 'b, { x: [a] }'), 'an update of a name of the pattern of the second parameter'],
	['default', snippet(button('a ||= 1;'), 'a = 1'), 'an assignment to a parameter with a default value'],
	['bind', snippet('<input bind:value={a} />'), 'a binding to a snippet parameter'],
	['bind-this', snippet('<div bind:this={a}></div>'), 'bind:this with a snippet parameter'],
	['legacy', snippet(button('a = 2;')), 'an assignment to a snippet parameter in legacy mode', LEGACY],
	['bind-legacy', snippet('<input bind:value={a} />'), 'a binding to a snippet parameter in legacy mode', LEGACY]
]);

group('id', [ID], [
	['let', `${script('let id = $props.id();')}\n${button("id = 'x';")}`, 'an assignment to $props.id() declared with let'],
	['var', script("var id = $props.id();\n\tfunction f() {\n\t\tid += 'x';\n\t}"), 'an assignment to $props.id() declared with var'],
	['bind-let', `${script('let id = $props.id();')}\n<input bind:value={id} />\n`, 'a binding to $props.id() declared with let'],
	['bind-this-var', `${script('var id = $props.id();')}\n<div bind:this={id}></div>\n`, 'bind:this with $props.id() declared with var'],
	['const', `${script('const id = $props.id();')}\n${button("id = 'x';")}`, 'an assignment to $props.id() declared with const'],
	['bind-const', `${script('const id = $props.id();')}\n<input bind:value={id} />\n`, 'a binding to $props.id() declared with const'],
	['shadowed', `${script("let id = $props.id();\n\tfunction f(id) {\n\t\tid = 'x';\n\t}")}\n{#if true}{let id = $state(1)}<input bind:value={id} />{/if}\n`, 'assignments to other bindings with the name of $props.id()']
]);

group('pattern', [PATTERNS], [
	['array', script('const a = 1;\n\tlet b;\n\t[b, , a] = [];'), 'a constant as an element of an array pattern'],
	['object', script('const a = 1;\n\t({ a } = {});'), 'a constant as a shorthand property of an object pattern'],
	['nested', script('const a = 1;\n\tlet b;\n\t({ b, x: [{ y: a }] } = {});'), 'a constant at the third level of a pattern'],
	['after-rest', script('const a = 1;\n\tlet o = {};\n\t({ x: a, ...o.p } = {});'), 'a constant next to a rest element'],
	['import', `${script(`import { a } from './x.js';`)}\n${button('[[a]] = [[1]];')}`, 'an import in a nested array pattern'],
	['in-default', script('const a = 1;\n\tlet b;\n\t[b = (a = 2)] = [];'), 'an assignment to a constant in the default value of a pattern'],
	['in-key', script('const a = 1;\n\tlet b;\n\t({ [a++]: b } = {});'), 'an update of a constant in a computed key of a pattern'],
	['in-declaration', script('const a = 1;\n\tlet { b = (a = 2) } = {};'), 'an assignment to a constant in the default value of a declaration'],
	['in-for-head', script('const a = 1;\n\tlet o = [];\n\tfor (o[a = 0] of [1]);'), 'an assignment to a constant inside the head of a for-of statement']
]);

const MEMBERS = 'a.b = 1; a.b.c++; a[0] ??= 1; [a.b, ...a.c] = []; ({ x: a.b = 1 } = {}); for (a.b of []); delete a.b;';
group('allowed', [ALLOWED], [
	['variables', `${script('let a = $state(1);\n\tvar b = 1;\n\tfunction f() {}\n\tclass C {}\n\tfunction g(p, [q] = []) {\n\t\ta = b = f = C = p = q = 1;\n\t\ta++, --b, (f ??= 1);\n\t\t[a, { x: b, ...f }, [C = 1], ...p] = [];\n\t\tfor (a of []);\n\t\tfor (b in {});\n\t\ttry {} catch (e) {\n\t\t\te = 1;\n\t\t}\n\t}')}\n${button('a = b = f = C = 1; [a, ...b] = [];')}\n<input bind:value={a} /><div bind:this={b}></div>\n`, 'variables, functions, classes and parameters of the script'],
	['snippet-names', `${script('function f() {\n\t\ts = null;\n\t}')}\n{#snippet s()}{/snippet}\n{#if true}{#snippet t()}{/snippet}${button('s = t = null; [s, ...t] = [];')}{/if}\n`, 'the names of snippets'],
	['places', `${placeScript('let a = $state(1);')}\n${PLACES.map(([, , f]) => f('a = 2')).filter((t) => !/snippet s|svelte:(body|head)/.test(t)).join('\n')}\n`, 'a variable in the places of the template'],
	['globals', `${script('function f() {\n\t\tx = 1;\n\t\ty++;\n\t\t[x, ...z] = [];\n\t}')}\n${button('x = 1; ({ y } = {});')}`, 'global references'],
	['declaration-tag', `{#if true}{let a = $state(1)}${button('a = 2; a++; [a] = [];')}<input bind:value={a} />{/if}\n`, 'a {let} declaration tag'],
	['shadowed', `${script(`import { i } from './x.js';\n\tconst a = 1;\n\tfunction f(a) {\n\t\ta = 2;\n\t\t{\n\t\t\tlet i = 1;\n\t\t\ti = 2;\n\t\t}\n\t}`)}\n{#each [1] as e, n}{#if e}{let e = $state(1)}{let n = $state(1)}${button('e = 2; n = 2; let a; a = 1;')}<input bind:value={e} />{/if}{/each}\n${snippet('{#if p}{let p = $state(1)}<input bind:value={p} />{/if}', 'p')}`, 'inner variables with the names of constants, imports, each items and snippet parameters'],
	['members', `${script(`import * as i from './x.js';\n\tconst c = $state({});\n\tfunction f(a = c) {\n\t\t${MEMBERS.replace(/\ba\b/g, 'c')}\n\t\ti.x.y = 1;\n\t}`)}\n${button(MEMBERS.replace(/\ba\b/g, 'c'))}<input bind:value={c.v} /><div bind:this={c.d}></div>\n{#each [{}] as e, n}{@const k = {}}${button(`${MEMBERS.replace(/\ba\b/g, 'e')} n.x = 1; k.x = 1;`)}<input bind:value={e.v} />{/each}\n{#await {} then t}${button('t.x = 1;')}{:catch r}${button('r.x++;')}{/await}\n${snippet(`${button(MEMBERS.replace(/\ba\b/g, 'p'))}<input bind:value={p.v} />`, 'p')}`, 'members of constants, imports, each items, indexes, then values, errors and snippet parameters'],
	['members-legacy', `${script(`import * as i from './x.js';\n\tconst c = {};\n\tfunction f() {\n\t\tc.x = 1;\n\t\ti.x.y = 1;\n\t}`)}\n<input bind:value={c.v} />\n<Foo let:l>${button('l.x = 1;')}<input bind:value={l.v} /></Foo>\n${snippet('<input bind:value={p.v} />', 'p')}`, 'members of constants, imports, let: directives and snippet parameters in legacy mode', LEGACY],
	['let-hidden', `${script('let a = 1;')}\n<Foo let:a><p slot="s">${button('a = 2;').trim()}</p></Foo>\n<Foo let:a onclick={() => (a = 2)} />\n`, 'a variable with the name of a let: directive, in a named slot and in the start tag of the component', LEGACY],
	['function-binding', `${script('const a = 1;')}\n<input bind:value={() => a, () => {}} />\n{#each [1] as e, n}<input bind:value={() => e, () => n} />{/each}\n`, 'getter and setter pairs that read a constant, an each item and an index'],
	['ts-member', script('const c = { x: 1 };\n\t(c as any).x = 2;\n\tc!.x++;\n\t(c.x as any) = 3;', ' lang="ts"'), 'members of a constant with TypeScript wrappers']
]);
group('allowed', [ALLOWED], [
	['module-file', `import * as i from './x.js';\nconst c = {};\nlet a = 1;\nexport function f(c2, a2) {\n\ta = 2;\n\tf = null;\n\tc.x = 1;\n\ti.x.y++;\n\t[c.x, a] = [];\n\t{\n\t\tlet c = 1;\n\t\tc = 2;\n\t\ta2 = c2 = 1;\n\t}\n\tg = 1;\n}\n`, 'variables, a function, members, parameters and a global reference in a Svelte module']
], { module: true });

// ---- the syntax trees --------------------------------------------------------------------------

/** The nodes that the model keeps as `node`s and `esConverter` removes. */
const KEEP = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression', 'ExportDefaultDeclaration']);

/** A copy of an ESTree node in which the nodes to keep have another type, so that `esConverter`
 *  writes them as `node`s. @param {any} n @returns {any} */
function mark(n) {
	if (Array.isArray(n)) return n.map(mark);
	if (!n || typeof n !== 'object' || n instanceof RegExp) return n;
	/** @type {any} */
	const o = {};
	for (const k of Object.keys(n)) o[k] = k === 'metadata' || k === 'loc' ? undefined : mark(n[k]);
	if (KEEP.has(o.type)) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.expression ?? o.declaration };
	if (o.type === 'ExportNamedDeclaration' && o.declaration) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.declaration };
	return o;
}

/** Removes the prefix of `mark`. @param {any} t @returns {any} */
const unmark = (t) => JSON.parse(JSON.stringify(t).replaceAll('"type":"Keep:', '"type":"'));

const TEMPLATE = /^(Root|Fragment|Text|Comment|.*Tag|.*Block|Attribute|SpreadAttribute|.*Directive|RegularElement|Component|Svelte[A-Z].*|SlotElement|TitleElement)$/;

/** The value of a `let:` directive as a binding pattern (Annex B): `parse` gives an object or array
 *  literal. @param {any} n @returns {any} */
function patternOf(n) {
	if (n?.type === 'ObjectExpression') return { ...n, type: 'ObjectPattern', properties: n.properties.map(patternOf) };
	if (n?.type === 'ArrayExpression') return { ...n, type: 'ArrayPattern', elements: n.elements.map(patternOf) };
	if (n?.type === 'Property') return { ...n, value: patternOf(n.value) };
	if (n?.type === 'AssignmentExpression') return { ...n, type: 'AssignmentPattern', left: patternOf(n.left) };
	if (n?.type === 'SpreadElement') return { ...n, type: 'RestElement', argument: patternOf(n.argument) };
	return n;
}

/** The syntax trees of the statements of the scripts and of every JavaScript fragment of the
 *  template of a component. @param {string} source */
function treesOf(source) {
	const ast = /** @type {any} */ (parse(source, { modern: true }));
	const { conv } = esConverter(cpMap(source));
	/** @type {any[]} */
	const trees = [];
	const js = (/** @type {any} */ n) => trees.push(unmark(conv(mark(n))));
	for (const s of [ast.module, ast.instance]) if (s) s.content.body.forEach(js);
	const visit = (/** @type {any} */ n) => {
		if (Array.isArray(n)) return void n.forEach(visit);
		if (!n || typeof n !== 'object' || typeof n.type !== 'string') return;
		if (n.type === 'BlockStatement' || !TEMPLATE.test(n.type)) return void js(n);
		if (n.type === 'ConstTag') {
			js(n.declaration.declarations[0].id);
			js(n.declaration.declarations[0].init);
			return;
		}
		if (n.type === 'DeclarationTag') return void js(n.declaration);
		if (n.type === 'LetDirective') return void (n.expression && js(patternOf(n.expression)));
		for (const k of Object.keys(n)) {
			if (['metadata', 'module', 'instance', 'css', 'options', 'comments', 'loc'].includes(k)) continue;
			// the name of a snippet block is in the abstract syntax
			if (n.type === 'SnippetBlock' && k === 'expression') continue;
			visit(n[k]);
		}
	};
	visit(ast.fragment);
	if (ast.options) visit(ast.options.attributes);
	return trees;
}

// ---- the tests ---------------------------------------------------------------------------------

const seen = new Set();
const inputs = cases.map((c) => {
	if (seen.has(c.name)) throw new Error(`two cases have the name ${c.name}`);
	seen.add(c.name);
	try {
		if (c.module) return { roots: treesOf(`<script module>${c.source}</script>`) };
		return { ...extInput(convert(c.source, c.options), c.source), trees: treesOf(c.source) };
	} catch (e) {
		throw new Error(`${c.name}: ${/** @type {any} */ (e).message}`);
	}
});
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['check-assignments'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

const q = (/** @type {any} */ v) => JSON.stringify(v);
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, { error: number, accepted: number }>} */
const stats = {};
cases.forEach((c, i) => {
	const r = outs[i];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	if (r.mode !== (c.options?.runes === false ? 'legacy' : 'runes')) throw new Error(`${c.name}: the mode is ${r.mode}`);
	const errors = [...new Set(r.diagnostics.map((/** @type {any} */ d) => d.code))];
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	for (const s of c.spec) (stats[s] ??= { error: 0, accepted: 0 })[errors.length ? 'error' : 'accepted']++;
	let body = errors.length ? `\tkind: 'compile-error',\n\terror: { code: '${errors[0]}' }` : `\tkind: 'compile'`;
	if (c.options) body += `,\n\tcompileOptions: { runes: ${c.options.runes} }`;
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/03-scoping-03.js from the Lean model
// (formal/lean/SvelteStatic/Pkg03Scoping03*.lean, Annex D, \`check-assignments\`). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${q(c.spec)},
	description: ${q(`${c.description} (generated from the Lean model)`)},
${body}
});
`
	);
	files.set(`${c.name}/${c.module ? 'main.svelte.js' : 'main.svelte'}`, c.source);
});

/** The files under a directory, relative to it. @param {string} dir @returns {string[]} */
const list = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((x) => x.isFile()).map((x) => path.relative(dir, path.join(x.parentPath, x.name))) : []);

if (check) {
	const problems = [];
	const present = new Set(list(OUT));
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${cases.length} tests in ${KEY} are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`wrote ${cases.length} tests to ${path.relative(ROOT, OUT)}`);
	console.table(stats);
}
