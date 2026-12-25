#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-01-source-text-03) for the early errors of
 * the imports and the exports of component scripts (sec-script-imports-early-errors,
 * sec-script-exports-early-errors), for the exports that are accepted
 * (sec-script-exports-instance), and for the scope of the module script
 * (source.module-script.scope) from `svelte-model check-exports`
 * (formal/lean/SvelteStatic/Pkg01SourceText03*.lean).
 *
 * The command gives the diagnostics of a component or a Svelte module, the named exports of the
 * module of the component, the snippets that are exportable, and what each reference resolves to.
 * It also evaluates the theorems on the input: the diagnostics are the same without the
 * re-exports, and in runes mode without the `export` of the `var` declarations; and it decides the
 * hypothesis of the theorems about reassigned variables (`TreesOk`). The script fails if one of them
 * is false for a generated case.
 *
 * - default-*: the default exports of either script;
 * - derived-*, state-*, let-*, var-*: exported variable declarations and the export specifiers
 *   that name them;
 * - reexport-*: exports with a `from` clause, also in Svelte modules;
 * - undefined-*, snippet-*: export specifiers that name a declaration, a snippet or nothing;
 * - internal-*, hooks-*: imports from `svelte/internal` and of `beforeUpdate` and `afterUpdate`;
 * - run-*: the named exports of the module of a component, a snippet that another component
 *   imports and renders, and the values that references in the two scripts and the template read.
 *
 * Not generated, because the reference deviates: `export * as default` in a script
 * (sec-annex-f-star-as-default); a specifier with a `from` clause in a module script or a Svelte
 * module (sec-annex-f-reexport) whose local name is that of a derived or of a reassigned state
 * variable of the script; and an export specifier before the declaration that it names, if that is
 * a derived or a reassigned state variable (sec-annex-f-export-before-declaration).
 *
 *   node tools/lean-packages/01-source-text-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';
import { codesInput } from '../lean-check/codes.js';
import { extInput, moduleInput } from '../lean-check/es.js';
import { sideTable, declarations } from '../lean-check/unified.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-01-source-text-03';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/**
 * `svelte` is the source text of a Svelte module; `ts` selects lang="ts".
 * @typedef {{ module?: string, instance?: string, template?: string, svelte?: string, ts?: boolean }} Part
 * @typedef {Part & { name: string, options?: any, spec: string[], description: string }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string | string[]} ids @param {string} description @param {Part & { options?: any }} p */
const add = (name, ids, description, p) => cases.push({ name, spec: [ids].flat(), description, ...p });
const RUNES = { runes: true };
const LEGACY = { runes: false };

/** @param {Part} p */
function source(p) {
	if (p.svelte !== undefined) return `${p.svelte}\n`;
	const script = (/** @type {string} */ attrs, /** @type {string} */ s) => `<script${attrs}${p.ts ? ' lang="ts"' : ''}>\n${s.replace(/^(?=.)/gm, '\t')}\n</script>\n\n`;
	return (p.module ? script(' module', p.module) : '') + (p.instance ? script('', p.instance) : '') + `${p.template ?? '<p>text</p>'}\n`;
}

// ---- default exports ---------------------------------------------------------------------------
const DECLARATION = 'source.export.default-declaration';
const SPECIFIER = 'source.export.default-specifier';
for (const place of /** @type {const} */ (['module', 'instance'])) {
	add(`default-value-${place}`, DECLARATION, `export default of a value in the ${place} script`, { [place]: 'export default 1;' });
	add(`default-function-${place}`, DECLARATION, `export default of a function in the ${place} script`, { [place]: 'export default function f() {}' });
	add(`default-specifier-${place}`, SPECIFIER, `An export specifier with the exported name default in the ${place} script`, { [place]: 'const a = 1;\nexport { a as default };' });
	add(`default-specifier-from-${place}`, SPECIFIER, `An export specifier with the exported name default and a from clause in the ${place} script`, { [place]: "export { default } from './other.js';" });
}
add('default-class-legacy', DECLARATION, 'export default of a class in legacy mode', { options: LEGACY, module: 'export default class {}' });
add('default-string', SPECIFIER, 'The exported name default written as a string literal', { instance: "const a = 1, b = 2;\nexport { b, a as 'default' };" });
add('default-string-from', SPECIFIER, 'The exported name default written as a string literal, with a from clause', { module: "export { a as 'default' } from './other.js';" });
add('default-imported', [SPECIFIER, 'source.export.star-as-default'], 'default as the name of the export of the other module, and export * as another name, are accepted', { module: "export { default as a } from './other.js';\nexport * as b from './other.js';" });
add('default-type', SPECIFIER, 'A type-only export specifier with the exported name default is erased', { ts: true, module: 'type A = 1;\nexport { type A as default };' });
add('default-type-declaration', [SPECIFIER, 'source.export.undefined'], 'A type-only export declaration with the exported name default, and one of a name that is not declared, are erased', { ts: true, module: 'type A = 1;\nexport type { A as default };\nexport type { B };' });

// ---- deriveds ----------------------------------------------------------------------------------
const DERIVED = 'source.export.derived';
const DERIVED_SPECIFIER = 'source.export.derived-module-specifier';
for (const place of /** @type {const} */ (['module', 'instance'])) {
	add(`derived-const-${place}`, DERIVED, `export const of a derived in the ${place} script`, { [place]: 'export const d = $derived(1);' });
	add(`derived-var-${place}`, [DERIVED, 'source.export.instance-var'], `export var of a derived in the ${place} script`, { [place]: 'export var d = $derived(1);' });
}
add('derived-by', DERIVED, 'export const of a derived created by $derived.by, with a pattern', { instance: 'export const { a, b: [c] } = $derived.by(() => ({ a: 1, b: [2] }));' });
add('derived-let', DERIVED, 'export let of a derived in the module script', { module: 'export let d = $derived(1);' });
add('derived-legacy', DERIVED, 'In legacy mode $derived is a store subscription and the variable is not a derived', { options: LEGACY, instance: "import { derived } from './stores.js';\nexport const d = $derived;" });
add('derived-cast', DERIVED, 'export const of a derived whose initializer has a type assertion', { ts: true, instance: 'export const d = $derived(1) as number;' });
add('derived-specifier', DERIVED_SPECIFIER, 'An export specifier of the module script that names a derived', { module: 'const d = $derived(1);\nexport { d };' });
add('derived-specifier-alias', DERIVED_SPECIFIER, 'An export specifier with an alias, the second of two', { module: 'const a = 1;\nlet d = $derived.by(() => a);\nexport { a, d as e };' });
add('derived-specifier-instance', DERIVED_SPECIFIER, 'An export specifier of the instance script that names a derived', { instance: 'let d = $derived(1);\nexport { d };' });
add('derived-specifier-other-scope', DERIVED_SPECIFIER, 'An export specifier that names a constant, with a derived of the same name in the instance script', { module: 'const d = 1;\nexport { d };', instance: 'const d = $derived(1);', template: '{d}' });

// ---- state variables ---------------------------------------------------------------------------
const STATE = 'source.export.state-reassigned';
const STATE_SPECIFIER = 'source.export.state-module-specifier';
const MUTATED = 'source.export.state-not-reassigned';
for (const [name, statement, template, what] of [
	['assigned', 's = 2;', '', 'assigned in a statement'],
	['updated', 'const f = () => s++;', '', 'updated in a function'],
	['pattern', 'const f = (v) => {\n\t[s] = v;\n};', '', 'the target of a destructuring assignment'],
	['template', '', '<button onclick={() => (s += 1)}>a</button>', 'assigned in the template'],
	['bound', '', '<input bind:value={s} />', 'bound in the template']
]) {
	add(`state-${name}-instance`, STATE, `An exported state variable of the instance script that is ${what}`, { instance: `export const o = 1;\nexport var s = $state(1);${statement && `\n${statement}`}`, template: template || undefined });
	add(`state-${name}-specifier`, STATE_SPECIFIER, `An export specifier of the module script that names a state variable that is ${what}`, { module: `let s = $state(1);${statement && `\n${statement}`}\nexport { s };`, template: template || undefined });
}
add('state-declared-module', STATE, 'An exported state variable of the module script that the instance script assigns', { module: 'export let s = $state.raw(1);', instance: 's = 2;' });
add('state-raw-specifier', STATE_SPECIFIER, 'An export specifier with an alias that names a $state.raw variable that the instance script assigns', { module: 'let s = $state.raw(1);\nexport { s as t };', instance: 'const f = () => (s = 2);' });
add('state-specifier-instance', STATE_SPECIFIER, 'An export specifier of the instance script that names a reassigned state variable', { instance: 'let s = $state(1);\ns = 2;\nexport { s };' });
add('state-shadowed', [STATE, MUTATED], 'Only a parameter and a local variable with the name of the state variable are assigned', { module: 'let s = $state(1);\nexport { s };\nexport const f = (s) => (s = 2);', instance: 'let s = 1;\ns = 2;' });
add('state-shadowed-function', [STATE_SPECIFIER, MUTATED], 'A variable of a function with the name of the state variable is assigned in a nested function', { module: 'let s = $state(1);\nexport { s };', instance: 'function f() {\n\tlet s = 1;\n\treturn () => s++;\n}' });
for (const [name, statement, template, what, ts] of /** @type {Array<[string, string, string | undefined, string, boolean]>} */ ([
	['compound', 's ??= 2;', undefined, 'the target of a compound assignment', false],
	['rest', 'const f = (v) => ({ a: { b: s = 1 } } = v);', undefined, 'an element with a default value of a nested pattern', false],
	['rest-element', 'const f = (v) => ([, ...s] = v);', undefined, 'the rest element of a pattern', false],
	['cast', '(s as number) = 2;', undefined, 'the target of an assignment with a type assertion', true],
	['non-null', 's!++;', undefined, 'the operand of an update with a non-null assertion', true],
	['bound-this', '', '<p bind:this={s}>text</p>', 'bound with bind:this', false],
	['nested', '', '{#each [1] as i}{#if i}<button onclick={() => { const f = () => (s = i); f(); }}>a</button>{/if}{/each}', 'assigned in a nested function in a block', false]
]))
	add(`state-${name}`, STATE_SPECIFIER, `An export specifier of the module script that names a state variable that is ${what}`, { ts, module: `let s = $state(1);\nexport { s };`, instance: statement || undefined, template });
add('state-shorthand', STATE_SPECIFIER, 'An export specifier of the module script that names a state variable that a shorthand bind: directive binds', { module: "let value = $state('');\nexport { value };", template: '<input bind:value />' });
for (const [name, s, template, what] of [
	['member', 's.a = 1;\ns.b++;\ndelete s.a;\n[s.a] = [2];', undefined, 'its properties are assigned, updated and deleted'],
	['method', 's.list = [];\ns.list.push(1);', '<button onclick={() => s.list.pop()}>a</button>', 'methods of its properties change it'],
	['bound', '', '<input bind:value={s.a} />', 'one of its properties is bound'],
	['pattern', '({ a: s.a, b: [s.b = 1, ...s.c] } = { b: [] });\ns.a.b ??= 1;\ns[s.a]--;', undefined, 'its properties are the elements of a pattern and the targets of compound assignments and updates'],
	['head', 'for (s.a of [1]);\nfor (s.b in {});', undefined, 'its properties are the heads of for statements'],
	['each', '', '{#each s.list as item}<input bind:value={item.a} />{/each}', 'the properties of its items are bound']
]) {
	add(`state-mutated-${name}-instance`, MUTATED, `An exported state variable of the instance script: ${what}`, { instance: `export const s = $state({});${s && `\n${s}`}`, template });
	add(`state-mutated-${name}-module`, MUTATED, `An export specifier of the module script that names a state variable: ${what}`, { module: `const s = $state({});${s && `\n${s}`}\nexport { s };`, template });
}

// ---- export let and export var -----------------------------------------------------------------
const LET = 'source.export.let-runes';
const VAR = 'source.export.instance-var';
add('let-runes', LET, 'export let in the instance script in runes mode', { options: RUNES, instance: 'export let x = 1;' });
add('let-legacy', LET, 'export let in the instance script in legacy mode', { options: LEGACY, instance: 'export let x = 1;', template: '{x}' });
add('let-module', LET, 'export let in the module script in runes mode', { options: RUNES, module: 'export let x = 1;' });
add('let-specifier', LET, 'An export specifier that names a let variable in runes mode', { options: RUNES, instance: 'let x = 1;\nexport { x };' });
add('var-plain', VAR, 'export var in runes mode', { options: RUNES, instance: 'export var x = 1, y;\nx = 2;' });
add('var-state', [VAR, MUTATED], 'export var of a state variable that is not reassigned', { instance: 'export var { a, ...b } = $state({ a: 1 });\nb.c = 1;' });

// ---- re-exports --------------------------------------------------------------------------------
const FROM = 'source.export.reexport-not-local';
const INSTANCE_FROM = 'source.export.instance-reexport';
for (const [mode, options] of /** @type {Array<[string, any]>} */ ([['runes', RUNES], ['legacy', LEGACY]])) {
	add(`reexport-named-${mode}`, INSTANCE_FROM, `export { ... } from in the instance script in ${mode} mode`, { options, instance: "export { a, b as c } from './other.js';\nconst a = 1;" });
	add(`reexport-all-${mode}`, INSTANCE_FROM, `export * from in the instance script in ${mode} mode`, { options, instance: "export * from './other.js';\nexport * as ns from './other.js';" });
}
add('reexport-instance-derived', [FROM, INSTANCE_FROM], 'A re-export of the instance script with the names of a derived and of a reassigned state variable', { instance: "let d = $derived(1), s = $state(1);\ns = 2;\nexport { d, s as t } from './other.js';" });
add('reexport-module-undefined', FROM, 'A re-export of the module script whose names are not declared', { module: "export { a, b as c } from './other.js';" });
add('reexport-module-alias', FROM, 'A re-export of the module script whose exported name is that of a derived', { module: "const d = $derived(1);\nexport { a as d } from './other.js';" });
add('reexport-module-namespace', FROM, 'export * as with the names of a derived and of a reassigned state variable', { module: "const d = $derived(1);\nlet s = $state(1);\ns = 2;\nexport * as d from './other.js';\nexport * as s from './other.js';" });
add('reexport-module-snippet', [FROM, 'source.export.snippet'], 'A re-export of the module script with the name of a snippet that is not exportable', { options: RUNES, module: "export { s } from './other.js';", instance: 'const x = 1;', template: '{#snippet s()}{x}{/snippet}\n{@render s()}' });
add('module-reexport', FROM, 'Re-exports of a Svelte module next to a derived and a reassigned state variable', { svelte: "let d = $derived(1);\nlet s = $state(1);\ns = 2;\nexport { a as d } from './other.js';\nexport * as s from './other.js';\nexport * from './other.js';" });
add('module-reexport-derived', [FROM, DERIVED_SPECIFIER], 'A re-export and an export specifier that names a derived in a Svelte module', { svelte: "let d = $derived(1);\nexport { a } from './other.js';\nexport { d };" });

// ---- names that are not declared ---------------------------------------------------------------
const UNDEFINED = 'source.export.undefined';
add('undefined-nothing', UNDEFINED, 'An export specifier that names nothing', { module: 'export { a };' });
add('undefined-alias', UNDEFINED, 'The second of two export specifiers names nothing', { module: 'const a = 1;\nexport { a, b as a2 };' });
add('undefined-global', UNDEFINED, 'An export specifier that names a global', { module: 'export { console };' });
add('undefined-nested', UNDEFINED, 'An export specifier that names a variable of a block', { module: '{\n\tlet a = 1;\n}\nexport { a };' });
add('undefined-instance', UNDEFINED, 'An export specifier that names a variable of the instance script', { module: 'export { a };', instance: 'const a = 1;' });
add('undefined-type', UNDEFINED, 'An export specifier that names a type-only import', { ts: true, module: "import type { a } from './other.js';\nexport { a };" });
add('undefined-import', UNDEFINED, 'Export specifiers that name imports of the module script', { module: "import a, { b as c } from './other.js';\nimport * as d from './other.js';\nexport { a, c, d };" });
add('undefined-instance-import', [UNDEFINED, 'source.module-script.scope'], 'An export specifier that names an import of the instance script', { module: 'export { a };', instance: "import a from './other.js';" });
add('undefined-declarations', UNDEFINED, 'Export specifiers that name a function, a class and a var of the module script', { module: 'export { f, A, v };\nfunction f() {}\nclass A {}\nvar v = 1;' });
add('undefined-redeclared', [UNDEFINED, 'source.module-script.scope'], 'An export specifier that names a var that the module script declares twice', { module: 'var a = 1;\nvar a = 2;\nexport { a };', template: '{a}' });

// ---- snippets ----------------------------------------------------------------------------------
const SNIPPET = 'source.export.snippet';
const X = 'const x = 1;';
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['plain', { template: '{#snippet a(p)}{p}{Math.max(1, 2)}{/snippet}' }, 'that references its parameter and a global'],
	['module-binding', { module: "import I from './I.svelte';\nconst m = 1;\nexport { a };", template: '{#snippet a(p = m)}{m}<I />{/snippet}' }, 'that references bindings of the module script'],
	['cycle', { template: '{#snippet a(n)}{#if n}{@render b(n - 1)}{/if}{/snippet}\n{#snippet b(n)}{@render a(n)}{@render b(n)}{/snippet}' }, 'that uses another snippet, which uses it'],
	['own-block', { template: '{#snippet a()}{#each [1] as i}{@const j = i}{i}{j}{/each}{#snippet c()}text{/snippet}{@render c()}{/snippet}' }, 'that references its own declarations'],
	['instance-binding', { instance: X, template: '{#snippet a()}{x}{/snippet}' }, 'that references a binding of the instance script'],
	['instance-import', { instance: "import x from './other.js';", template: '{#snippet a()}{x}{/snippet}' }, 'that references an import of the instance script'],
	['function-binding', { template: '{#snippet a()}{[1].map((v) => { const w = v; return w; })}{/snippet}' }, 'that references the declarations of a function in it'],
	['nested-reference', { instance: X, template: '{#snippet a()}{#if true}<p title={(() => x)()}>text</p>{/if}{/snippet}' }, 'that references a binding of the instance script in a nested function'],
	['through', { instance: X, template: '{#snippet a()}{@render b()}{/snippet}\n{#snippet b()}{@render c()}{/snippet}\n{#snippet c()}{x}{/snippet}' }, 'that uses, through another snippet, one that references the instance script'],
	['cycle-instance', { instance: X, template: '{#snippet a()}{@render b()}{/snippet}\n{#snippet b()}{@render a()}{x}{/snippet}' }, 'in a cycle with a snippet that references the instance script'],
	['nested', { template: '<div>\n\t{#snippet a()}text{/snippet}\n\t{@render a()}\n</div>' }, 'that is not at the top level of the template'],
	['store', { module: "import { s } from './other.js';\nexport { a };", template: '{#snippet a()}{$s}{/snippet}' }, 'that reads a store'],
	['declared-in-module', { module: 'const a = 1;\nexport { a };', instance: X, template: '{#snippet a()}{x}{/snippet}' }, 'whose name the module script declares']
]))
	add(`snippet-${name}`, SNIPPET, `An export specifier that names a snippet ${what}`, { options: RUNES, module: 'export { a };', ...p });

// ---- imports -----------------------------------------------------------------------------------
const INTERNAL = 'source.import.internal-forbidden';
const INTERNAL_LEGACY = 'source.import.internal-legacy';
const HOOKS = 'source.import.before-after-update';
add('internal-instance', INTERNAL, 'An import from svelte/internal/client in the instance script', { options: RUNES, instance: "import * as a from 'svelte/internal/client';" });
add('internal-module', INTERNAL, 'An import without bindings from svelte/internal in the module script', { options: RUNES, module: "import 'svelte/internal';" });
add('internal-prefix', INTERNAL, 'An import whose specifier only begins with svelte/internal', { instance: "import a from 'svelte/internals';\nconst s = $state(a);" });
add('internal-other', INTERNAL, 'Imports whose specifiers do not begin with svelte/internal, and a dynamic import', { options: RUNES, instance: "import a from './svelte/internal';\nimport b from 'svelte/intern';\nconst f = () => import('svelte/internal/client');" });
add('internal-type', INTERNAL, 'Type-only imports from svelte/internal are erased', { ts: true, options: RUNES, instance: "import type { A } from 'svelte/internal';\nimport { type B } from 'svelte/internal/client';" });
add('internal-export', INTERNAL, 'Re-exports from svelte/internal are not import declarations', { options: RUNES, module: "export { a } from 'svelte/internal/client';\nexport * from 'svelte/internal';" });
add('internal-legacy-instance', INTERNAL_LEGACY, 'An import from svelte/internal in the instance script in legacy mode', { options: LEGACY, instance: "import { a } from 'svelte/internal';" });
add('internal-legacy-module', INTERNAL_LEGACY, 'An import from svelte/internal/client in the module script of a component without runes', { module: "import * as a from 'svelte/internal/client';", instance: 'let x = 1;' });
add('internal-svelte-module', INTERNAL, 'An import from svelte/internal/client in a Svelte module', { svelte: "import { a } from 'svelte/internal/client';" });
add('hooks-before', HOOKS, 'An import of beforeUpdate in the instance script', { options: RUNES, instance: "import { onMount, beforeUpdate } from 'svelte';" });
add('hooks-after-module', HOOKS, 'An import of afterUpdate with another local name in the module script', { options: RUNES, module: "import { afterUpdate as a } from 'svelte';" });
add('hooks-string', HOOKS, 'Imports of beforeUpdate and afterUpdate written as string literals', { options: RUNES, instance: `import { "beforeUpdate" as b, 'afterUpdate' as a } from 'svelte';` });
add('hooks-other', HOOKS, 'Imports with the local name beforeUpdate, and from another module', { options: RUNES, module: "import { afterUpdate } from './svelte';", instance: "import { onMount as beforeUpdate } from 'svelte';" });
add('hooks-namespace', HOOKS, 'A namespace import of svelte whose beforeUpdate is read', { options: RUNES, instance: "import * as svelte from 'svelte';\nconst f = () => svelte.beforeUpdate(() => {});" });
add('hooks-type', HOOKS, 'A type-only import specifier of beforeUpdate is erased', { ts: true, options: RUNES, instance: "import { type beforeUpdate, onMount } from 'svelte';" });
add('hooks-legacy', HOOKS, 'An import of beforeUpdate and afterUpdate in legacy mode', { options: LEGACY, instance: "import { beforeUpdate, afterUpdate } from 'svelte';" });
add('hooks-svelte-module', HOOKS, 'An import of afterUpdate in a Svelte module', { svelte: "import { afterUpdate as a } from 'svelte';" });
add('hooks-svelte-module-string', HOOKS, 'An import of beforeUpdate written as a string literal in a Svelte module', { svelte: "import { 'beforeUpdate' as a, onMount } from 'svelte';" });

// ---- components that run -----------------------------------------------------------------------
/** A component that `main.svelte` imports as the namespace M; `renders` are the arguments of its
 * exported snippets. @type {Array<Case & { renders: Record<string, string> }>} */
const children = [
	{ name: 'run-snippet-exports', spec: [SNIPPET], description: 'The snippets that the module script exports are named exports of the module, and another component renders them', options: RUNES, module: "const m = 'm';\nexport const v = 1;\nexport { a, b as c, v as w };\nexport * as ns from './other.js';", template: '{#snippet a(p)}<i>{p}{m}</i>{/snippet}\n{#snippet b(p)}{@render a(p + p)}{/snippet}\n<p>child</p>', renders: { a: '1', c: '2' } },
	{ name: 'run-snippet-legacy', spec: [SNIPPET], description: 'An exported snippet of a component in legacy mode', options: LEGACY, module: 'export { a };', instance: "export let x = 'x';", template: '{#snippet a(p)}<i>{p}</i>{/snippet}\n<p>{x}</p>', renders: { a: '1' } }
];
/** The text of an exported snippet, for the argument 'p'. @type {Record<string, (p: string) => string>} */
const RENDERED = { 'run-snippet-exports a': (p) => `<i>${p}m</i>`, 'run-snippet-exports c': (p) => `<i>${p}${p}m</i>`, 'run-snippet-legacy a': (p) => `<i>${p}</i>` };

/** A component whose scripts and template read the names of `reads`; the initializers are strings. */
const OTHER = "export default 'import of the instance script';\n";
const reads = ['m', 'i', 's', 'c', 'imported'];
const guard = (/** @type {string} */ n) => `(typeof ${n} === 'undefined' ? 'nothing' : ${n})`;
/** @type {Case[]} */
const scopes = [
	{ name: 'run-scope', options: RUNES },
	{ name: 'run-scope-legacy', options: LEGACY }
].map(({ name, options }) => ({
	name,
	options,
	spec: ['source.module-script.scope'],
	description: `What the names of the declarations of the two scripts denote in the module script, the instance script and the template (${JSON.stringify(options).replace(/"/g, '')})`,
	module: `const m = 'module script';\nconst s = 'module script, shadowed';\nconst fromModule = () => [${reads.map(guard).join(', ')}];\n{\n\tconst c = 'block';\n}`,
	instance: `import imported from './other.js';\nconst i = 'instance script';\nconst s = 'instance script, shadowing';\nconst fromInstance = () => [${reads.map(guard).join(', ')}];`,
	template: `<p>{fromModule().join('; ')}</p>\n<p>{fromInstance().join('; ')}</p>\n<p>{[${reads.map(guard).join(', ')}].join('; ')}</p>`
}));
// ---- the models --------------------------------------------------------------------------------
/** @param {string} command @param {any} input */
const model = (command, input) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 29 }));

/** @type {string[]} */
const failures = [];
const all = [...cases, ...children, ...scopes];
const names = all.map((c) => c.name);
if (new Set(names).size !== names.length) throw new Error(`two cases have the same name: ${names.filter((n, i) => names.indexOf(n) !== i)}`);

// a Svelte module is also converted as a module script, for its top-level statements
const WRAP = '<script module>';
const texts = all.map(source);
const forms = all.map((c, k) => (c.svelte === undefined ? texts[k] : `${WRAP}${texts[k]}</script>`));
const conv = all.map((c, k) => convert(forms[k], c.options ?? {}));
const asts = await runAst(
	forms.map((text, k) => {
		const it = astItem(text, { fragments: conv[k].syntax.fragments });
		return { ...it, declarations: declarations(text, it) };
	}),
	{ command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } }
);
/** The entries of convert.js for the parameters of a snippet, with the parentheses that the model
 * includes in the fragment. @param {any} c */
function withParens(c) {
	const move = (/** @type {any[]} */ l) => l.flatMap((e) => (e.kind === 'parameters' ? [e, { ...e, span: { start: e.span.start - 1, stop: e.span.stop + 1 } }] : [e]));
	return { ...c, syntax: { ...c.syntax, fragments: move(c.syntax.fragments) }, static: { ...c.static, bound: move(c.static.bound) } };
}
const inputs = [];
for (const [k, c] of all.entries()) {
	if (!asts[k].ok) throw new Error(`${c.name}: the model rejects the source text: ${JSON.stringify(asts[k].error)}`);
	const base = { ...withParens(conv[k]), component: asts[k].component };
	inputs.push({
		...codesInput(base, forms[k], c.options ?? {}, { filename: '/main.svelte', warnings: [] }),
		es: extInput(base, forms[k]).es,
		side: sideTable(forms[k]),
		// the same positions as in the module script
		...(c.svelte === undefined ? {} : { module: await moduleInput(' '.repeat(WRAP.length) + texts[k]) })
	});
}
const outs = model('check-exports', inputs);

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
const count = (/** @type {string} */ k) => (stats[k] = (stats[k] ?? 0) + 1);
/** @param {any} o */
const objectText = (o) => JSON.stringify(o).replace(/"(\w+)":/g, '$1: ').replace(/,/g, ', ').replace(/\{/g, '{ ').replace(/\}/g, ' }');
const header = (/** @type {string} */ from) => `// Generated by tools/lean-packages/01-source-text-03.js from the Lean models\n// (${from}). Do not edit: regenerate.\nimport { defineTest } from '#harness';\n\n`;

/** The error code of the model for a case, after the checks of the theorems.
 * @param {Case} c @param {any} out @returns {string | undefined} */
function verdict(c, out) {
	if (out.error) return void failures.push(`${c.name}: ${out.error}`);
	if (!out.reexportKept) failures.push(`${c.name}: the diagnostics change without the re-exports`);
	if (c.svelte !== undefined) {
		if (!out.exportsAgree) failures.push(`${c.name}: moduleExports does not find the exports of the module`);
	} else if (!out.treesOk) failures.push(`${c.name}: TreesOk, the hypothesis of the theorems about reassigned variables, does not hold`);
	else if (out.varOk && !out.varKept) failures.push(`${c.name}: the diagnostics change without the export of the var declarations`);
	const errors = new Set(out.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code));
	// the specification does not order early errors
	if (errors.size > 1) failures.push(`${c.name}: several codes: ${[...errors]}`);
	return [...errors][0];
}
/** @param {Case} c @param {string} mode @param {string[]} rest */
function testFile(c, mode, rest) {
	const options = Object.entries(c.options ?? {}).map(([k, v]) => `${k}: ${objectText(v)}`);
	const parts = [
		`\tspec: ${JSON.stringify(c.spec)}`,
		`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)}`,
		...rest.slice(0, 1),
		...(options.length ? [`\tcompileOptions: { ${options.join(', ')} }`] : []),
		...rest.slice(1)
	];
	return `${header(`formal/lean/SvelteStatic, \`check-exports\`; ${mode}`)}export default defineTest({\n${parts.join(',\n')}\n});\n`;
}

cases.forEach((c, k) => {
	const code = verdict(c, outs[k]);
	count(code ?? 'compile');
	files.set(`${c.name}/${c.svelte === undefined ? 'main.svelte' : 'main.svelte.js'}`, texts[k]);
	files.set(`${c.name}/test.js`, testFile(c, c.svelte === undefined ? `${outs[k].mode} mode` : 'a Svelte module', [`\tkind: '${code ? 'compile-error' : 'compile'}'`, ...(code ? [`\terror: { code: '${code}' }`] : [])]));
});

children.forEach((c, k) => {
	const out = outs[cases.length + k];
	const code = verdict(c, out);
	if (code) failures.push(`${c.name}: ${code}`);
	count('runtime');
	const snippets = out.exports.filter((/** @type {string[]} */ e) => e[1] === 'snippet').map((/** @type {string[]} */ e) => e[0]);
	if (JSON.stringify(snippets) !== JSON.stringify(Object.keys(c.renders))) failures.push(`${c.name}: the exported snippets are ${snippets}`);
	// the default export is the component (source.interface.default-export)
	const keys = [...out.exports.map((/** @type {string[]} */ e) => e[0]), 'default'].sort();
	files.set(`${c.name}/Child.svelte`, texts[cases.length + k]);
	if (texts[cases.length + k].includes('./other.js')) files.set(`${c.name}/other.js`, OTHER);
	files.set(`${c.name}/main.svelte`, `<script>\n\timport * as M from './Child.svelte';\n</script>\n\n<p>{Object.keys(M).sort().join(' ')}</p>\n${snippets.map((n) => `{@render M.${n}('${c.renders[n]}')}`).join('\n')}\n`);
	files.set(`${c.name}/test.js`, testFile({ ...c, options: undefined }, `${out.mode} mode`, [`\tkind: 'runtime'`, `\thtml: ${JSON.stringify(`<p>${keys.join(' ')}</p> ${snippets.map((n) => RENDERED[`${c.name} ${n}`](c.renders[n])).join(' ')}`)}`]));
});

scopes.forEach((c, k) => {
	const at = cases.length + children.length + k;
	const out = outs[at];
	const code = verdict(c, out);
	if (code) failures.push(`${c.name}: ${code}`);
	count('runtime');
	const text = texts[at];
	/** The string that the declaration of a reference gives. @param {number | null} start */
	const value = (start) => {
		if (start === null) return 'nothing';
		if (text.startsWith('imported from', start)) return /'(.*)'/.exec(OTHER)?.[1];
		return /^\w+ = '([^']*)'/.exec(text.slice(start))?.[1];
	};
	const places = ['const fromModule', 'const fromInstance', '<p>{[('].map((p) => text.indexOf(p));
	const rows = places.map((from) => reads.map((n) => {
		const v = value(out.refs.filter((/** @type {any} */ r) => r.name === n && r.start > from).sort((/** @type {any} */ a, /** @type {any} */ b) => a.start - b.start)[0].binding);
		if (v === undefined) failures.push(`${c.name}: no value for ${n}`);
		return v;
	}));
	files.set(`${c.name}/other.js`, OTHER);
	files.set(`${c.name}/main.svelte`, text);
	files.set(`${c.name}/test.js`, testFile(c, `${out.mode} mode`, [`\tkind: 'runtime'`, `\thtml: ${JSON.stringify(rows.map((r) => `<p>${r.join('; ')}</p>`).join(' '))}`]));
});
if (failures.length) {
	console.error(failures.join('\n'));
	process.exit(1);
}

// ---- the files ---------------------------------------------------------------------------------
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
	console.log(`${NAME}: ${names.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: names.length, ...stats }, null, 1));
}
