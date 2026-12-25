#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-03-scoping-02) for the early errors of
 * sec-scopes and sec-dollar-prefix from the Lean model of the static semantics
 * (formal/lean/SvelteStatic, `svelte-model scope-errors`, the functions `checkEs` and
 * `checkModuleU` that the theorems of the modules Pkg03Scoping02*.lean are about).
 *
 * A case is a source text of a component or of a Svelte module. The model says which early errors
 * it has: with one error code the test is a `compile-error` test with that code, and without an
 * error a `compile` test, so the script contains no expectation of its own. The cases with
 * `«name=text»` (a declaration and the text that it denotes) and `‹label|name›` (a reference,
 * shown at `{{label}}` in the expected HTML) are `runtime` tests: the model says which declaration
 * each reference resolves to (scope.instance-shadows-module).
 *
 * The component of the input is the abstract syntax that the model constructs from its own parse
 * of the source text (`svelte-model ast`); the ECMAScript trees come from tools/lean-check/es.js.
 * The abstract syntax of convert.js must give the same errors. The hypotheses of the theorems that
 * `scope-errors` evaluates (`DistinctSpans`, `TemplateNamesApart`, `ClassNameApart`,
 * `OnlyClassNameAt`, `ClassSpans`, `ClassNamesCovered`, `Covering`, `Inside`, `TreesWF`) must hold
 * on every case.
 *
 * Not generated, because the reference differs from the specification there:
 *
 * - a class expression whose name would be a store subscription, or is `$$props`, `$$restProps` or
 *   `$$slots` (a note of scope.dollar.class-expression describes the defect);
 * - a class expression `$C`, or a reference `$C`, inside a class expression named `C` (the same
 *   defect: the reference does not declare the names of class expressions);
 * - a function declaration inside a function body with a parameter of its own name (a note of
 *   scope.dollar.runes-declarations);
 * - `arguments`, and declarations with `$` names in runes mode, inside the pattern of an each
 *   block or of a `{:then}` or `{:catch}` clause; `arguments` as the name of an action, style
 *   directive or transition, or as the object of a component name; and a function expression with a
 *   parameter of its own name (defects that no note describes yet).
 * - a reference `$$x` in the module script, or in a default value of a snippet parameter or of a
 *   `{:then}` pattern, that a snippet `$$x` declares (the reference does not resolve it);
 * - a snippet of the root fragment with the name of an undeclared variable that a reactive statement
 *   assigns: by scope.top-level-snippet the name is declared, and by the reference it is not.
 *
 *   node tools/lean-packages/03-scoping-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { extInput, moduleInput } from '../lean-check/es.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-03-scoping-02';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

/** @typedef {{ name: string, source: string, html?: string, module?: boolean, options?: any, spec: string[], description: string }} Case */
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
	for (const [key, source, description, options] of rows) cases.push({ name: `${prefix}-${key}`, source, description, options, spec, ...more });
}
const instance = (/** @type {string} */ s) => `<script>\n\t${s}\n</script>\n`;
const module = (/** @type {string} */ s) => `<script module>\n\t${s}\n</script>\n`;
const ts = (/** @type {string} */ s) => `<script lang="ts">\n\t${s}\n</script>\n`;
const both = (/** @type {string} */ m, /** @type {string} */ i) => `${module(m)}\n${instance(i)}`;

// ---- scope.duplicate -----------------------------------------------------------------------------
group('duplicate', ['scope.duplicate'], [
	['each-pattern', '{#each [] as { a, b: a }}{a}{/each}\n', 'two names in an each context pattern'],
	['each-array-pattern', '{#each [] as [a, a]}{a}{/each}\n', 'two names in an each array pattern'],
	['each-rest-pattern', '{#each [] as { a, ...a }}{a}{/each}\n', 'a rest name of an each context pattern'],
	['each-index', '{#each [] as a, a}{a}{/each}\n', 'an each context name equal to the index name'],
	['each-pattern-index', '{#each [] as { x: [a] }, a}{a}{/each}\n', 'a name in an each context pattern equal to the index name'],
	['each-const', '{#each [] as a}{@const a = 1}{a}{/each}\n', 'an each context name and {@const} in the body'],
	['each-let', '{#each [] as a}{let a = 1}{a}{/each}\n', 'an each context name and a {let} tag in the body'],
	['each-snippet', '{#each [] as a}{#snippet a()}{/snippet}{/each}\n', 'an each context name and a snippet in the body'],
	['each-index-const', '{#each [] as a, i}{@const i = a}{i}{/each}\n', 'an each index name and {@const} in the body'],
	['each-index-let', '{#each [] as a, i}{let i = a}{i}{/each}\n', 'an each index name and a {let} tag in the body'],
	['each-index-snippet', '{#each [] as a, i}{a}{#snippet i()}{/snippet}{/each}\n', 'an each index name and a snippet in the body'],
	['each-nested', '{#each [] as a}{#if a}{@const a = 1}{a}{/if}{/each}\n', 'an each context name declared again in a nested fragment'],
	['each-else', '{#each [] as a}{a}{:else}{@const a = 1}{a}{/each}\n', 'an each context name declared in the {:else} branch'],
	['snippet-const', '{#snippet s(a)}{@const a = 1}{a}{/snippet}\n', 'a snippet parameter and {@const} in the body'],
	['snippet-let', '{#snippet s(a)}{let a = 1}{a}{/snippet}\n', 'a snippet parameter and a {let} tag in the body'],
	['snippet-snippet', '{#snippet s(a)}{#snippet a()}{/snippet}{/snippet}\n', 'a snippet parameter and a snippet in the body'],
	['snippet-nested', '{#snippet s(a)}{#if a}{@const a = 1}{a}{/if}{/snippet}\n', 'a snippet parameter declared again in a nested fragment'],
	['snippet-own-name', '{#snippet s(s)}{s}{/snippet}\n', 'a snippet parameter with the name of the snippet'],
	['then-pattern', '{#await 1 then [a, a]}{a}{/await}\n', 'two names in a {:then} pattern'],
	['catch-pattern', '{#await 1}{:catch { a, b: a }}{a}{/await}\n', 'two names in a {:catch} pattern'],
	['then-const', '{#await 1 then a}{@const a = 1}{a}{/await}\n', 'a {:then} name and {@const} in the branch'],
	['then-let', '{#await 1 then a}{let a = 1}{a}{/await}\n', 'a {:then} name and a {let} tag in the branch'],
	['then-snippet', '{#await 1 then a}{#snippet a()}{/snippet}{/await}\n', 'a {:then} name and a snippet in the branch'],
	['catch-const', '{#await 1}{:catch a}{@const a = 1}{a}{/await}\n', 'a {:catch} name and {@const} in the branch'],
	['catch-let', '{#await 1}{:catch a}{let a = 1}{a}{/await}\n', 'a {:catch} name and a {let} tag in the branch'],
	['catch-snippet', '{#await 1}{:catch a}{#snippet a()}{/snippet}{/await}\n', 'a {:catch} name and a snippet in the branch'],
	['then-catch', '{#await 1}{:then a}{a}{:catch a}{a}{/await}\n', 'one name in the {:then} and the {:catch} clause'],
	['then-nested', '{#await 1 then a}{#if a}{@const a = 1}{a}{/if}{/await}\n', 'a {:then} name declared again in a nested fragment'],
	['const-const', '{#if true}{@const a = 1}{@const a = 2}{a}{/if}\n', 'two {@const} tags'],
	['const-pattern', '{#if true}{@const { a, b: a } = {}}{a}{/if}\n', 'two names in the pattern of a {@const} tag'],
	['const-let', '{#if true}{@const a = 1}{let a = 2}{a}{/if}\n', 'a {@const} tag and a {let} tag'],
	['const-snippet', '{#if true}{@const a = 1}{#snippet a()}{/snippet}{/if}\n', 'a {@const} tag and a snippet'],
	['let-const', '{#if true}{let a = 1}{const a = 2}{a}{/if}\n', 'a {let} tag and a {const} tag'],
	['let-snippet', '{#if true}{let a = 1}{#snippet a()}{/snippet}{/if}\n', 'a {let} tag and a snippet'],
	['snippet-pair', '{#if true}{#snippet a()}{/snippet}{#snippet a()}{/snippet}{/if}\n', 'two snippets in a fragment'],
	['snippet-pair-root', '{#snippet a()}{/snippet}\n{#snippet a()}{/snippet}\n', 'two snippets in the root fragment'],
	['snippet-pair-element', '<div>{#snippet a()}{/snippet}{#snippet a()}{/snippet}</div>\n', 'two snippets in the children of an element'],
	['branches', '{#if true}{@const a = 1}{a}{:else}{@const a = 2}{a}{/if}\n', 'one name in two branches of an if block'],
	['siblings', '{#key 1}{@const a = 1}{a}{/key}\n{#key 2}{@const a = 2}{a}{/key}\n', 'one name in two key blocks'],
	['component-let', '<Foo let:a>{@const a = 1}{a}</Foo>\n', 'a let: directive of a component and {@const} in its content', LEGACY],
	['component-let-let', '<Foo let:a let:b={a}>{a}</Foo>\n', 'one name in two let: directives', LEGACY],
	['import-let', both('let a = 1;', `import { a } from './a.js';`), 'an import of the instance script and a let declaration of the module script'],
	['import-const', both('export const a = 1;', `import * as a from './a.js';`), 'a namespace import of the instance script and an exported constant of the module script'],
	['import-function', both('function a() {}', `import a from './a.js';`), 'a default import of the instance script and a function of the module script'],
	['import-class', both('class a {}', `import { b as a } from './a.js';`), 'an import of the instance script and a class of the module script'],
	['import-pattern', both('const { b: [a] } = { b: [1] };', `import { a } from './a.js';`), 'an import of the instance script and a name in a pattern of the module script'],
	['import-import', both(`import { a } from './a.js';`, `import { a } from './a.js';`), 'one name imported by both scripts'],
	['import-nested', both('function f() {\n\t\tlet a = 1;\n\t}', `import { a } from './a.js';`), 'an import of the instance script and a declaration inside a function of the module script'],
	['import-type', `<script lang="ts" module>\n\timport type { a } from './a.js';\n</script>\n\n${ts(`import { a } from './a.js';`)}`, 'an import of the instance script and a type-only import of the module script'],
	['var-function', instance('function f() {\n\t\tvar a = 1;\n\t\tvar a = 2;\n\t}'), 'two var declarations in a function body'],
	['var-function-function', instance('function f() {\n\t\tfunction a() {}\n\t\tvar a = 2;\n\t}'), 'a function declaration and a var declaration in a function body'],
	['var-parameter', instance('function f(a) {\n\t\tvar a = 2;\n\t}'), 'a var declaration with the name of a parameter'],
	['var-catch', instance('try {\n\t\tf();\n\t} catch (e) {\n\t\tvar e = 1;\n\t}'), 'a var declaration with the name of a catch parameter'],
	['parameter-function', instance('function f(a) {\n\t\tfunction a() {}\n\t}'), 'a function declaration with the name of a parameter'],
	['functions-instance', instance('function f() {\n\t\tfunction a() {}\n\t\tfunction a() {}\n\t}'), 'two function declarations in a function body of the instance script'],
	['functions-module', module('const f = () => {\n\t\tfunction a() {}\n\t\tfunction a() {}\n\t};'), 'two function declarations in the body of an arrow function of the module script'],
	['functions-method', instance('class A {\n\t\tm() {\n\t\t\tfunction a() {}\n\t\t\tfunction a() {}\n\t\t}\n\t}'), 'two function declarations in the body of a method'],
	['functions-template', '<button onclick={() => { function a() {} function a() {} }}>x</button>\n', 'two function declarations in the body of an arrow function of the template'],
	['functions-const', '{#if true}{@const { a = () => { function g() {} function g() {} } } = {}}{a}{/if}\n', 'two function declarations in a default value of a {@const} pattern'],
	['functions-nested', instance('function f() {\n\t\tfunction a() {}\n\t\treturn () => {\n\t\t\tfunction a() {}\n\t\t};\n\t}'), 'two function declarations in two function bodies'],
	['blocks', instance('{\n\t\tlet a = 1;\n\t}\n\t{\n\t\tlet a = 2;\n\t}'), 'one name in two blocks']
]);
group('duplicate-module', ['scope.duplicate'], [
	['functions', 'export function f() {\n\tfunction a() {}\n\tfunction a() {}\n}\n', 'two function declarations in a function body of a module'],
	['functions-arrow', 'export const f = () => {\n\tfunction a() {}\n\tfunction a() {}\n};\n', 'two function declarations in the body of an arrow function of a module'],
	['functions-nested', 'export function f() {\n\tfunction a() {}\n\treturn () => {\n\t\tfunction a() {}\n\t};\n}\n', 'two function declarations in two function bodies of a module'],
	['var', 'export function f() {\n\tfunction a() {}\n\tvar a = 1;\n}\n', 'a function declaration and a var declaration in a function body of a module'],
	['parameter', 'export function f(a) {\n\tfunction a() {}\n}\n', 'a function declaration of a module with the name of a parameter']
], { module: true });

// ---- scope.top-level-namespace -------------------------------------------------------------------
/** Declarations of the name `x` at the top level of the instance script. */
const TOP = /** @type {const} */ ([
	['let', 'let x = 1;', 'a let declaration'],
	['const', 'const x = 1;', 'a const declaration'],
	['var', 'var x = 1;', 'a var declaration'],
	['function', 'function x() {}', 'a function declaration'],
	['class', 'class x {}', 'a class declaration'],
	['pattern', 'const { a: [x] } = { a: [1] };', 'a name in a pattern'],
	['import', `import { x } from './x.js';`, 'an import'],
	['nested', 'function f() {\n\t\tlet x = 1;\n\t}', 'a declaration inside a function']
]);
for (const [key, decl, what] of TOP)
	group(`namespace-${key}`, ['scope.top-level-namespace'], [
		['snippet', `${instance(decl)}\n{#snippet x()}{/snippet}\n`, `${what} of the instance script and a snippet of the root fragment`],
		['tag', `${instance(decl)}\n{let x = 1}\n`, `${what} of the instance script and a declaration tag of the root fragment`]
	]);
group('namespace', ['scope.top-level-namespace'], [
	['prop', `${instance('export let x = 1;')}\n{#snippet x()}{/snippet}\n`, 'a prop and a snippet of the root fragment'],
	['tag-const', `${instance('const x = 1;')}\n{const x = 1}\n`, 'a constant of the instance script and a {const} tag of the root fragment'],
	['tag-pattern', `${instance('const x = 1;')}\n{let { a: [x] } = { a: [1] }}\n`, 'a constant of the instance script and a name in the pattern of a {let} tag'],
	['module', `${module('const x = 1;')}\n{#snippet x()}{/snippet}\n`, 'a constant of the module script and a snippet of the root fragment'],
	['fragment', `${instance('const x = 1;')}\n{#if true}{#snippet x()}{/snippet}{/if}\n`, 'a constant of the instance script and a snippet of another fragment'],
	['tag-fragment', `${instance('const x = 1;')}\n<div>{let x = 1}{x}</div>\n`, 'a constant of the instance script and a declaration tag in the children of an element']
]);

// ---- scope.module-import-conflict, scope.instance-shadows-module ----------------------------------
for (const [key, spec, what] of [
	['named', '{ x }', 'a named import'],
	['alias', '{ y as x }', 'an import with another local name'],
	['default', 'x', 'a default import'],
	['namespace', '* as x', 'a namespace import']
])
	group(`import-conflict-${key}`, ['scope.module-import-conflict'],
		TOP.filter(([k]) => k !== 'import').map(([k, decl, w]) => [k, both(`import ${spec} from './x.js';`, decl), `${what} of the module script and ${w} of the instance script`]));
group('import-conflict', ['scope.module-import-conflict'], [
	['second', both(`import { x } from './x.js';`, 'let y = 1, x = 2;'), 'an import of the module script and the second declarator of a declaration'],
	['prop', both(`import { x } from './x.js';`, 'export let x = 1;'), 'an import of the module script and a prop'],
	['block', both(`import { x } from './x.js';`, '{\n\t\tlet x = 1;\n\t}'), 'an import of the module script and a declaration in a block']
]);
for (const [mkey, mdecl, mwhat] of [
	['let', 'let x = 1;', 'a let declaration'],
	['const', 'export const x = 1;', 'an exported constant'],
	['function', 'function x() {}', 'a function declaration'],
	['class', 'class x {}', 'a class declaration']
])
	group(`shadows-${mkey}`, ['scope.instance-shadows-module'],
		TOP.map(([k, decl, w]) => [k, both(mdecl, decl), `${mwhat} of the module script and ${w} of the instance script`]));
/** The declarations of the runtime cases; every value is a function, so that every form can show its text. */
for (const [key, decl, what] of [
	['let', `let «b=instance» = () => 'instance';`, 'a let declaration'],
	['var', `var «b=instance» = () => 'instance';`, 'a var declaration'],
	['function', `function «b=instance»() {\n\t\treturn 'instance';\n\t}`, 'a function declaration'],
	['class', `class «b=instance» {\n\t\tstatic call() {\n\t\t\treturn 'instance';\n\t\t}\n\t}`, 'a class declaration'],
	['pattern', `const { x: [«b=instance»] } = { x: [() => 'instance'] };`, 'a name in a pattern'],
	['state', `let «b=instance» = $state(() => 'instance');\n\tconst set = () => (b = null);`, 'state']
])
	cases.push({
		name: `shadows-runtime-${key}`,
		source: `<script module>\n\tconst «b=module» = () => 'module';\n\tconst m = () => ‹module|b›.call();\n</script>\n\n<script>\n\t${decl}\n\tconst i = () => ‹instance|b›.call();\n</script>\n\n<i>{m()}</i><i>{i()}</i><i>{‹template|b›.call()}</i>{#if true}<i>{‹nested|b›.call()}</i>{/if}{#each [1] as n}<i>{n}{‹each|b›.call()}</i>{/each}\n`,
		html: '<i>{{module}}</i><i>{{instance}}</i><i>{{template}}</i><i>{{nested}}</i><i>1{{each}}</i>',
		options: RUNES,
		spec: ['scope.instance-shadows-module'],
		description: `${what} of the instance script with the name of a constant of the module script`
	});

// ---- scope.arguments -----------------------------------------------------------------------------
/** Places of the expression `E` in a component, with the kind of the place. */
const SCRIPT_PLACES = /** @type {const} */ ([
	['top', 'console.log(arguments);', 'at the top level'],
	['arrow', 'const f = () => arguments;', 'in an arrow function'],
	['arrow-nested', 'const f = () => { return () => arguments; };', 'in an arrow function in an arrow function'],
	['arrow-default', 'const f = (a = arguments) => a;', 'in a default value of an arrow function'],
	['typeof', 'const t = typeof arguments;', 'as an operand of typeof'],
	['computed-key', 'class A {\n\t\t[arguments[0]] = 1;\n\t}', 'in a computed key of a class field'],
	['heritage', 'class A extends arguments[0] {}', 'in the heritage of a class'],
	['function', 'function f() {\n\t\treturn arguments;\n\t}', 'in a function declaration'],
	['function-arrow', 'function f() {\n\t\treturn () => arguments;\n\t}', 'in an arrow function in a function declaration'],
	['function-default', 'function f(a = arguments) {\n\t\treturn a;\n\t}', 'in a default value of a function declaration'],
	['function-expression', 'const f = function () {\n\t\treturn arguments;\n\t};', 'in a function expression'],
	['method', 'const o = {\n\t\tm() {\n\t\t\treturn arguments;\n\t\t}\n\t};', 'in a method of an object'],
	['getter', 'const o = {\n\t\tget g() {\n\t\t\treturn arguments;\n\t\t},\n\t\tset g(v) {\n\t\t\tconsole.log(arguments);\n\t\t}\n\t};', 'in a getter and a setter'],
	['class-method', 'class A {\n\t\tconstructor() {\n\t\t\tthis.a = arguments;\n\t\t}\n\t\tm() {\n\t\t\treturn arguments;\n\t\t}\n\t}', 'in a constructor and a method of a class'],
	['property', 'const o = { arguments: 1 };\n\tconsole.log(o.arguments);', 'as a property name']
]);
for (const [key, source, what] of SCRIPT_PLACES) {
	group('arguments-instance', ['scope.arguments'], [[key, instance(source), `arguments ${what} of the instance script`]]);
	group('arguments-script-module', ['scope.arguments'], [[key, module(source), `arguments ${what} of the module script`]]);
	group('arguments-module', ['scope.arguments'], [[key, `${source.replace(/\n\t/g, '\n')}\n`, `arguments ${what} of a module`]], { module: true });
}
group('arguments-template', ['scope.arguments'], [
	['tag', '{arguments}\n', 'arguments in an expression tag'],
	['attribute', '<div title={arguments}></div>\n', 'arguments in an attribute'],
	['attribute-part', '<div title="a{arguments}"></div>\n', 'arguments in a part of an attribute'],
	['spread', '<div {...arguments}></div>\n', 'arguments in a spread attribute'],
	['handler', '<button onclick={() => console.log(arguments)}>x</button>\n', 'arguments in an arrow function of an event handler'],
	['handler-function', '<button onclick={function () { console.log(arguments); }}>x</button>\n', 'arguments in a function expression of an event handler'],
	['if', '{#if arguments}x{/if}\n', 'arguments in the test of an if block'],
	['each', '{#each arguments as a}{a}{/each}\n', 'arguments in the collection of an each block'],
	['each-key', '{#each [] as a (arguments)}{a}{/each}\n', 'arguments in the key of an each block'],
	['await', '{#await arguments then a}{a}{/await}\n', 'arguments in the expression of an await block'],
	['key', '{#key arguments}x{/key}\n', 'arguments in the expression of a key block'],
	['html', '{@html arguments}\n', 'arguments in an {@html} tag'],
	['const', '{#if true}{@const a = arguments}{a}{/if}\n', 'arguments in a {@const} tag'],
	['let', '{let a = arguments}\n', 'arguments in a {let} tag'],
	['snippet-default', '{#snippet s(a = arguments)}{a}{/snippet}\n', 'arguments in a default value of a snippet parameter'],
	['render', '{#snippet s(a)}{a}{/snippet}\n{@render s(arguments)}\n', 'arguments in a {@render} tag'],
	['class-directive', '<div class:a={arguments}></div>\n', 'arguments in a class directive'],
	['style-directive', '<div style:color={arguments}></div>\n', 'arguments in a style directive'],
	['class-shorthand', '<div class:arguments></div>\n', 'arguments in a shorthand class directive'],
	['component', '<svelte:component this={arguments} />\n', 'arguments in the expression of svelte:component'],
	['let-directive', '<Foo let:arguments>{arguments}</Foo>\n', 'a let: directive that declares arguments', LEGACY],
	['bind', '<input bind:value={arguments[0]} />\n', 'arguments in a bind: directive'],
	['attach', '<div {@attach arguments}></div>\n', 'arguments in an {@attach} tag'],
	['use', '<div use:f={arguments}></div>\n', 'arguments in the parameter of an action'],
	['transition', '<div transition:f={arguments}></div>\n', 'arguments in the parameter of a transition'],
	['element', '<svelte:element this={arguments} />\n', 'arguments in the expression of svelte:element'],
	['else-if', '{#if a}x{:else if arguments}y{/if}\n', 'arguments in the test of an {:else if} branch'],
	['pending', '{#await 1}{arguments}{/await}\n', 'arguments in the pending branch of an await block'],
	['catch', '{#await 1}{:catch e}{e}{arguments}{/await}\n', 'arguments in a {:catch} branch'],
	['object-shorthand', '{JSON.stringify({ arguments })}\n', 'arguments as a shorthand property'],
	['field-arrow', '{typeof class { x = () => { function f() { return arguments; } } }}\n', 'arguments in a function in a class field']
]);

// ---- scope.dollar.binding, scope.dollar.prefix, scope.dollar.depth -------------------------------
/** Declarations of a name in a script, at the depths of sec-functiondepth. */
const DECLS = /** @type {const} */ ([
	['let', (n) => `let ${n} = 1;`, 'a let declaration'],
	['var', (n) => `var ${n} = 1;`, 'a var declaration'],
	['pattern', (n) => `const { a: [${n}] } = { a: [1] };`, 'a name in a pattern'],
	['function', (n) => `function ${n}() {}`, 'a function declaration'],
	['class', (n) => `class ${n} {}`, 'a class declaration'],
	['import', (n) => `import { a as ${n} } from './a.js';`, 'an import'],
	['function-expression', (n) => `const f = function ${n}() {};`, 'the name of a function expression'],
	['block', (n) => `{\n\t\tlet ${n} = 1;\n\t}`, 'a declaration in a block'],
	['for', (n) => `for (let ${n} = 0; ${n} < 1; ${n}++);`, 'a declaration in the head of a for statement'],
	['for-of', (n) => `for (const ${n} of []);`, 'a declaration in the head of a for-of statement'],
	['switch', (n) => `switch (1) {\n\t\tcase 1:\n\t\t\tlet ${n} = 1;\n\t}`, 'a declaration in a switch statement'],
	['catch', (n) => `try {\n\t\tf();\n\t} catch (${n}) {}`, 'a catch parameter'],
	['body', (n) => `function f() {\n\t\tlet ${n} = 1;\n\t}`, 'a declaration in the body of a function'],
	['body-function', (n) => `function f() {\n\t\tfunction ${n}() {}\n\t}`, 'a function declaration in the body of a function'],
	['body-class', (n) => `function f() {\n\t\tclass ${n} {}\n\t}`, 'a class declaration in the body of a function'],
	['body-expression', (n) => `function f() {\n\t\treturn function ${n}() {};\n\t}`, 'the name of a function expression in the body of a function'],
	['body-catch', (n) => `function f() {\n\t\ttry {\n\t\t\tf();\n\t\t} catch (${n}) {}\n\t}`, 'a catch parameter in the body of a function'],
	['method', (n) => `class A {\n\t\tm() {\n\t\t\tlet ${n} = 1;\n\t\t}\n\t}`, 'a declaration in the body of a method'],
	['arrow-expression', (n) => `const f = () => function ${n}() {};`, 'the name of a function expression in an arrow function with an expression body'],
	['rest', (n) => `const { ...${n} } = {};`, 'a rest name in a pattern'],
	['for-in', (n) => `for (var ${n} in {});`, 'a var declaration in the head of a for-in statement'],
	['static-block', (n) => `class A {\n\t\tstatic {\n\t\t\tlet ${n} = 1;\n\t\t}\n\t}`, 'a declaration in a class static block'],
	['field-arrow', (n) => `class A {\n\t\tx = () => {\n\t\t\tlet ${n} = 1;\n\t\t};\n\t}`, 'a declaration in an arrow function of a class field'],
	['deep', (n) => `function f() {\n\t\treturn () => {\n\t\t\tlet ${n} = 1;\n\t\t};\n\t}`, 'a declaration two function bodies deep'],
	['deep-expression', (n) => `function f() {\n\t\treturn () => {\n\t\t\treturn function ${n}() {};\n\t\t};\n\t}`, 'the name of a function expression two function bodies deep'],
	['deep-catch', (n) => `function f() {\n\t\treturn () => {\n\t\t\ttry {\n\t\t\t\tf();\n\t\t\t} catch (${n}) {}\n\t\t};\n\t}`, 'a catch parameter two function bodies deep']
]);
const DEPTH = ['scope.dollar.depth', 'scope.dollar.runes-declarations', 'scope.dollar.unchecked'];
for (const [nk, n, req] of [
	['binding', '$', 'scope.dollar.binding'],
	['prefix', '$x', 'scope.dollar.prefix'],
	['prefix-dollars', '$$x', 'scope.dollar.prefix']
])
	for (const [key, decl, what] of DECLS) {
		// the three names at the top level, and `$x` everywhere
		if (nk !== 'prefix' && !['let', 'function', 'class', 'import', 'catch', 'body'].includes(key)) continue;
		const spec = [req, ...DEPTH];
		group(nk, spec, [
			[`instance-legacy-${key}`, instance(decl(n)), `${what} named ${n} in the instance script in legacy mode`, LEGACY],
			[`instance-runes-${key}`, instance(decl(n)), `${what} named ${n} in the instance script in runes mode`, RUNES],
			[`script-module-${key}`, module(decl(n)), `${what} named ${n} in the module script in legacy mode`, LEGACY]
		]);
		group(nk, spec, [[`module-${key}`, `${decl(n).replace(/\n\t/g, '\n')}\n`, `${what} named ${n} in a module`]], { module: true });
	}
group('prefix-reactive', ['scope.dollar.prefix', ...DEPTH], [
	['block', instance('$: {\n\t\tlet $x = 1;\n\t}'), 'a declaration in the block of a reactive statement', LEGACY],
	['module-script', module('$: {\n\t\tlet $x = 1;\n\t}'), 'a declaration in the block of a labeled statement of the module script', LEGACY]
]);
// declarations of the template
for (const [nk, n, req] of [['binding', '$', 'scope.dollar.binding'], ['prefix', '$x', 'scope.dollar.prefix']])
	group(`${nk}-template`, [req, 'scope.dollar.runes-declarations'], [
		['let', `{let ${n} = 1}\n`, `a {let} tag that declares ${n}`],
		['const', `{#if true}{const ${n} = 1}{/if}\n`, `a {const} tag that declares ${n}`],
		['let-pattern', `{let { a: [${n}] } = { a: [1] }}\n`, `a {let} tag that declares ${n} in a pattern`],
		['arrow', `<button onclick={() => { let ${n} = 1; }}>x</button>\n`, `a declaration named ${n} in an arrow function of the template in runes mode`, RUNES],
		['arrow-legacy', `<button onclick={() => { let ${n} = 1; }}>x</button>\n`, `a declaration named ${n} in an arrow function of the template in legacy mode`, LEGACY],
		['function', `<button onclick={() => { function ${n}() {} }}>x</button>\n`, `a function declaration named ${n} in the template in runes mode`, RUNES],
		['class', `<button onclick={() => { class ${n} {} }}>x</button>\n`, `a class declaration named ${n} in the template in runes mode`, RUNES],
		['expression', `<button onclick={function ${n}() {}}>x</button>\n`, `a function expression named ${n} in the template in runes mode`, RUNES],
		['catch', `<button onclick={() => { try { f(); } catch (${n}) {} }}>x</button>\n`, `a catch parameter named ${n} in the template in runes mode`, RUNES],
		['const-default', `{#if true}{@const { a = () => { let ${n} = 1; } } = {}}{a}{/if}\n`, `a declaration named ${n} in a default value of a {@const} pattern`, RUNES],
		['snippet-default', `{#snippet s({ a = () => { let ${n} = 1; } })}{a}{/snippet}\n`, `a declaration named ${n} in a default value of a snippet parameter`, RUNES]
	]);

// ---- scope.dollar.params-exempt, scope.dollar.type-import-exempt, scope.dollar.unchecked ---------
for (const [nk, n] of [['binding', '$'], ['prefix', '$x'], ['prefix-dollars', '$$x']]) {
	const PARAMS = /** @type {Array<[string, string, string]>} */ ([
		['function', `function f(${n}) {\n\t\treturn ${n};\n\t}`, 'a parameter of a function declaration'],
		['expression', `const f = function (${n}) {\n\t\treturn ${n};\n\t};`, 'a parameter of a function expression'],
		['arrow', `const f = (${n}) => ${n};`, 'a parameter of an arrow function'],
		['method', `class A {\n\t\tm(${n}) {\n\t\t\treturn ${n};\n\t\t}\n\t}`, 'a parameter of a method'],
		['setter', `const o = {\n\t\tset a(${n}) {}\n\t};`, 'a parameter of a setter'],
		['pattern', `const f = ({ a: [${n}] }) => ${n};`, 'a name in the pattern of a parameter'],
		['rest', `const f = (...${n}) => ${n};`, 'a rest parameter'],
		['deep', `const f = () => {\n\t\treturn () => {\n\t\t\treturn (${n}) => ${n};\n\t\t};\n\t};`, 'a parameter two function bodies deep']
	]);
	for (const [key, source, what] of PARAMS) {
		if (nk !== 'prefix' && !['function', 'arrow'].includes(key)) continue;
		group(`parameter-${nk}`, ['scope.dollar.params-exempt'], [
			[`${key}-legacy`, instance(source), `${what} named ${n} in legacy mode`, LEGACY],
			[`${key}-runes`, instance(source), `${what} named ${n} in runes mode`, RUNES],
			[`${key}-script-module`, module(source), `${what} named ${n} in the module script`]
		]);
		group(`parameter-${nk}`, ['scope.dollar.params-exempt'], [[`${key}-module`, `${source.replace(/\n\t/g, '\n')}\n`, `${what} named ${n} in a module`]], { module: true });
	}
	group(`type-import-${nk}`, ['scope.dollar.type-import-exempt'], [
		['declaration', ts(`import type { ${n} } from './a';`), `import type { ${n} }`],
		['specifier', ts(`import { type ${n} } from './a';`), `import { type ${n} }`],
		['alias', ts(`import { type T as ${n} } from './a';`), `import { type T as ${n} }`],
		['default', ts(`import type ${n} from './a';`), `import type ${n}`],
		['namespace', ts(`import type * as ${n} from './a';`), `import type * as ${n}`],
		['module', `<script lang="ts" module>\n\timport type { ${n} } from './a';\n</script>\n`, `import type { ${n} } in the module script`],
		['value', ts(`import { type T, ${n} } from './a';`), `import { type T, ${n} }: the second name is a value`]
	]);
	// the import is accepted, but declares nothing (ts.erase.static)
	group(`type-import-${nk}`, ['scope.dollar.type-import-exempt', 'ts.erase.static', ...(nk === 'prefix' ? [] : ['scope.dollar.global-reference'])], [
		['reference', ts(`import type { ${n} } from './a';\n\tconsole.log(${n});`), `a reference to import type { ${n} } in the instance script`],
		['reference-specifier', ts(`import { type ${n} } from './a';\n\tconsole.log(${n});`), `a reference to import { type ${n} } in the instance script`],
		['reference-template', `${ts(`import type { ${n} } from './a';`)}\n{${n}}\n`, `a reference to import type { ${n} } in the template`],
		['reference-value', ts(`import type { ${n} } from './a';\n\tconst f = (${n}) => ${n};`), `a parameter with the name of import type { ${n} }`]
	]);
	group(`unchecked-${nk}`, ['scope.dollar.unchecked'], [
		['each', `{#each [1] as ${n}}{${n}}{/each}\n`, `an each context named ${n}`],
		['each-pattern', `{#each [[1]] as [${n}]}{${n}}{/each}\n`, `a name ${n} in an each context pattern`],
		['each-index', `{#each [1] as a, ${n}}{a}{${n}}{/each}\n`, `an each index named ${n}`],
		['snippet', `{#if true}{#snippet ${n}()}x{/snippet}{@render ${n}()}{/if}\n`, `a snippet named ${n}`],
		['snippet-parameter', `{#snippet s(${n})}{${n}}{/snippet}\n{@render s(1)}\n`, `a snippet parameter named ${n}`],
		['const', `{#if true}{@const ${n} = 1}{${n}}{/if}\n`, `a {@const} tag that declares ${n}`],
		['then', `{#await 1 then ${n}}{${n}}{/await}\n`, `a {:then} name ${n}`],
		['catch', `{#await 1}{:catch ${n}}{${n}}{/await}\n`, `a {:catch} name ${n}`],
		['let', `<Foo let:${n}>{${n}}</Foo>\n`, `a let: directive named ${n}`, LEGACY],
		['let-alias', `<Foo let:a={${n}}>{${n}}</Foo>\n`, `a let: directive that declares ${n}`, LEGACY]
	]);
}

// ---- scope.dollar.class-expression ---------------------------------------------------------------
/** @type {Array<[string, string, string]>} */
const CLASS_NAMES = [['dollar', '$', '$'], ['dollars', '$$x', '$$x'], ['undeclared', '$foo', '$foo with no declaration of foo'], ['rune', '$state', '$state'], ['derived', '$derived', '$derived'], ['props', '$props', '$props'], ['effect', '$effect', '$effect'], ['bindable', '$bindable', '$bindable'], ['inspect', '$inspect', '$inspect'], ['host', '$host', '$host']];
for (const [key, n, what] of CLASS_NAMES) {
	group(`class-instance-${key}`, ['scope.dollar.class-expression'], [
		['default', instance(`const c = class ${n} {};`), `a class expression named ${what} in the instance script`],
		['runes', instance(`const c = class ${n} {};`), `a class expression named ${what} in the instance script in runes mode`, RUNES],
		['function', instance(`function f() {\n\t\treturn class ${n} {};\n\t}`), `a class expression named ${what} in a function of the instance script`]
	]);
	group(`class-module-${key}`, ['scope.dollar.class-expression'], [
		['top', `export const c = class ${n} {};\n`, `a class expression named ${what} in a module`],
		['function', `export function f() {\n\treturn class ${n} {};\n}\n`, `a class expression named ${what} in a function of a module`]
	], { module: true });
}
group('class', ['scope.dollar.class-expression'], [
	['script-module-undeclared', module('const c = class $C {};'), 'a class expression named $C in the module script'],
	['script-module-rune', module('const c = class $state {};'), 'a class expression named $state in the module script'],
	['template', '{#if true}{@const c = class $foo {}}{typeof c}{/if}\n', 'a class expression named $foo in the template'],
	['scoped-parameter', instance('function f(C) {\n\t\treturn class $C {};\n\t}'), 'a class expression named $C where C is a parameter'],
	['scoped-parameter-declared', instance('let C = 1;\n\tfunction f(C) {\n\t\treturn class $C {};\n\t}'), 'a class expression named $C where C is a parameter and a variable of the instance script'],
	['scoped-block', instance('let C = 1;\n\t{\n\t\tlet C = 2;\n\t\tconsole.log(C, class $C {});\n\t}'), 'a class expression named $C where C is declared in the block'],
	['scoped-function-name', instance('const f = function C() {\n\t\treturn class $C {};\n\t};'), 'a class expression named $C in a function expression named C'],
	['scoped-module-script', module('let C = 1;\n\tfunction f(C) {\n\t\treturn class $C {};\n\t}'), 'a class expression named $C in the module script where C is a parameter'],
	['scoped-runes', instance('function f(C) {\n\t\treturn class $C {};\n\t}'), 'a class expression named $C where C is a parameter, in runes mode', RUNES],
	['scoped-legacy', instance('function f(C) {\n\t\treturn class $C {};\n\t}'), 'a class expression named $C where C is a parameter, in legacy mode', LEGACY],
	['scoped-template', '<button onclick={(C) => class $C {}}>x</button>\n', 'a class expression named $C in the template where C is a parameter'],
	['scoped-each', '{#each [1] as C}{C}{typeof class $C {}}{/each}\n', 'a class expression named $C where C is an each context'],
	['type-import', ts(`import type { $foo } from './a';\n\tconst c = class $foo {};`), 'a class expression whose name only a type-only import has'],
	['resolved-parameter', instance('const f = ($x) => class $x {};'), 'a class expression whose name resolves to a parameter'],
	['resolved-each', '{#each [1] as $x}{typeof class $x {}}{/each}\n', 'a class expression whose name resolves to an each context'],
	['resolved-snippet-parameter', '{#snippet s($x)}{typeof class $x {}}{/snippet}\n', 'a class expression whose name resolves to a snippet parameter'],
	['plain', instance('const c = class C {};'), 'a class expression whose name does not start with $']
]);
group('class-module', ['scope.dollar.class-expression'], [
	['undeclared-store', 'export const c = class $C {};\n', 'a class expression named $C with no declaration of C'],
	['store', 'const C = 1;\nexport const c = class $C {};\n', 'a class expression named $C with a declaration of C'],
	['store-reference', 'const C = 1;\nexport const c = () => $C;\n', 'the reference $C with a declaration of C'],
	['rune-reference', 'export const c = $state;\n', 'the reference $state'],
	['resolved', 'export const f = ($x) => class $x {};\n', 'a class expression whose name resolves to a parameter'],
	['props', 'export const c = class $$props {};\n', 'a class expression named $$props']
], { module: true });

// ---- scope.dollar.global-reference ---------------------------------------------------------------
/** @type {Array<[string, string]>} */
const GLOBAL_NAMES = [['dollar', '$'], ['dollars', '$$'], ['name', '$$foo'], ['props', '$$props'], ['rest-props', '$$restProps'], ['slots', '$$slots']];
for (const [key, n] of GLOBAL_NAMES) {
	group(`global-${key}`, ['scope.dollar.global-reference'], [
		['instance', instance(`console.log(${n});`), `the reference ${n} in the instance script`, LEGACY],
		['function', instance(`const f = () => ${n};`), `the reference ${n} in a function of the instance script`, LEGACY],
		['template', `{${n}}\n`, `the reference ${n} in the template`, LEGACY],
		['parameter', instance(`const f = (${n}) => ${n};`), `the reference ${n} that resolves to a parameter`, LEGACY],
		['each', `{#each [1] as ${n}}{${n}}{/each}\n`, `the reference ${n} that resolves to an each context`, LEGACY],
		['property', instance(`console.log(globalThis.${n});`), `${n} as a property name`, LEGACY]
	]);
	group(`global-${key}`, ['scope.dollar.global-reference'], [
		['module', `export const f = () => ${n};\n`, `the reference ${n} in a module`],
		['module-parameter', `export const f = (${n}) => ${n};\n`, `the reference ${n} in a module that resolves to a parameter`]
	], { module: true });
}
group('global', ['scope.dollar.global-reference'], [
	['script-module', module('console.log($$foo);'), 'the reference $$foo in the module script'],
	['runes', instance('console.log($);'), 'the reference $ in runes mode', RUNES],
	['outside-each', '{#each [1] as $$i}{$$i}{/each}{$$i}\n', 'the reference $$i after the each block that declares it'],
	['attribute', '<div title={$$foo}></div>\n', 'the reference $$foo in an attribute']
]);

// ---- the model -----------------------------------------------------------------------------------
{
	const seen = new Set();
	for (const c of cases) {
		if (seen.has(c.name)) throw new Error(`two cases ${c.name}`);
		seen.add(c.name);
	}
}

/**
 * Removes the marks of a source text: the declarations by their position with their text, and the
 * references by their label with their position.
 * @param {string} text
 */
function unmark(text) {
	/** @type {Map<number, string>} */
	const decls = new Map();
	/** @type {Map<string, { name: string, at: number }>} */
	const refs = new Map();
	let out = '';
	let last = 0;
	for (const m of text.matchAll(/«([^=»]+)=([^»]+)»|‹([^|›]+)\|([^›]+)›/g)) {
		out += text.slice(last, m.index);
		last = m.index + m[0].length;
		if (m[1]) {
			decls.set(out.length, m[2]);
			out += m[1];
		} else {
			refs.set(m[3], { name: m[4], at: out.length });
			out += m[4];
		}
	}
	out += text.slice(last);
	if (/[^\x00-\x7f]/.test(out)) throw new Error('a source text is not ASCII');
	return { source: out, decls, refs };
}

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

const marked = cases.map((c) => unmark(c.source));
/** @type {any[]} */
const inputs = [];
for (const [k, c] of cases.entries()) {
	const { source } = marked[k];
	try {
		inputs.push(c.module ? { module: await moduleInput(source) } : extInput(convert(source, c.options ?? {}), source));
	} catch (e) {
		throw new Error(`${c.name}: ${/** @type {any} */ (e).message}`);
	}
}
const components = cases.map((_, k) => k).filter((k) => !cases[k].module);
const parsed = await runAst(
	components.map((k) => astItem(marked[k].source, { fragments: inputs[k].syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);
const own = [...inputs];
components.forEach((k, i) => {
	const p = parsed[i];
	if (!p.ok) throw new Error(`${cases[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
	own[k] = rekey(inputs[k], p.component);
});
/** @param {any[]} xs @returns {any[]} */
const run = (xs) => JSON.parse(execFileSync(BIN, ['scope-errors'], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));
const outs = run(own);
const other = run(inputs);

const q = (/** @type {any} */ v) => JSON.stringify(v);
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, { error: number, accepted: number }>} */
const stats = {};
/** @type {string[]} */
const problems = [];
cases.forEach((c, k) => {
	const r = outs[k];
	const { source, decls, refs } = marked[k];
	if (r.error || other[k].error) return problems.push(`${c.name}: ${r.error ?? other[k].error}`);
	const codes = (/** @type {any} */ x) => q(x.errors.map((/** @type {any} */ e) => [e.code, e.span.stop]).sort());
	if (codes(r) !== codes(other[k])) problems.push(`${c.name}: the abstract syntax of convert.js gives ${codes(other[k])}, that of the model ${codes(r)}`);
	for (const [h, v] of Object.entries(r.hypotheses)) if (v !== true) problems.push(`${c.name}: the hypothesis ${h} does not hold`);
	const errors = [...new Set(r.errors.map((/** @type {any} */ e) => e.code))];
	if (errors.length > 1) problems.push(`${c.name}: several codes: ${errors}`);

	/** The text that the declaration of a reference has. */
	const denoted = (/** @type {string} */ label) => {
		const ref = refs.get(label);
		const found = r.references.filter((/** @type {any} */ x) => x.span.start === ref?.at && x.name === ref?.name);
		const text = found.length === 1 && found[0].at && decls.get(found[0].at.start);
		if (!text) throw new Error(`${c.name}: ${label} denotes ${q(found)}`);
		return text;
	};
	let body;
	if (c.html !== undefined) {
		if (errors.length) problems.push(`${c.name}: ${errors}`);
		body = `\tkind: 'runtime',\n\thtml: ${q(c.html.replace(/\{\{([\w-]+)\}\}/g, (_, l) => denoted(l)))}`;
	} else body = errors.length ? `\tkind: 'compile-error',\n\terror: { code: '${errors[0]}' }` : `\tkind: 'compile'`;
	if (c.options) body += `,\n\tcompileOptions: { runes: ${c.options.runes} }`;
	for (const s of c.spec) (stats[s] ??= { error: 0, accepted: 0 })[errors.length ? 'error' : 'accepted']++;

	const head =
		`// Generated by tools/lean-packages/03-scoping-02.js from the Lean model of the static semantics\n` +
		`// (formal/lean/SvelteStatic, Annex D, \`scope-errors\`). Do not edit: regenerate.\n` +
		`import { defineTest } from '#harness';\n\n`;
	files.set(`${c.name}/test.js`, `${head}export default defineTest({\n\tspec: ${q(c.spec)},\n\tdescription: ${q(`${c.description} (generated from the Lean model)`)},\n${body}\n});\n`);
	files.set(`${c.name}/${c.module ? 'main.svelte.js' : 'main.svelte'}`, source);
});
if (problems.length) {
	console.error(problems.join('\n'));
	process.exit(1);
}

// ---- files ---------------------------------------------------------------------------------------
/** @type {string[]} */
const present = [];
(function walk(/** @type {string} */ dir) {
	if (!fs.existsSync(dir)) return;
	for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
		const p = path.join(dir, e.name);
		if (e.isDirectory()) walk(p);
		else present.push(path.relative(OUT, p));
	}
})(OUT);
const extra = present.filter((f) => !files.has(f));
const different = [...files].filter(([f, text]) => !present.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== text).map(([f]) => f);
if (check) {
	for (const f of extra) console.error(`extra: ${KEY}/${f}`);
	for (const f of different) console.error(`missing or different: ${KEY}/${f}`);
	if (extra.length || different.length) process.exit(1);
	console.log(`${cases.length} tests in ${KEY} are up to date`);
} else {
	for (const f of extra) fs.rmSync(path.join(OUT, f));
	for (const f of different) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, /** @type {string} */ (files.get(f)));
	}
	// directories without files
	if (fs.existsSync(OUT)) for (const e of fs.readdirSync(OUT)) if (!fs.readdirSync(path.join(OUT, e)).length) fs.rmdirSync(path.join(OUT, e));
	console.log(`${cases.length} tests in ${KEY}`);
	console.table(stats);
}
