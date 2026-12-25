#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-03-scoping-04) for the classification of
 * dollar references (sec-store-subscription-classification, sec-store-subscriptions-early-errors,
 * sec-store-subscriptions-warnings) from the Lean model `svelte-model check-stores`
 * (formal/lean/SvelteStatic/Pkg03Scoping04*.lean), the functions that the theorems of the package
 * are about.
 *
 * - `probe` cases are `runtime` tests. A component reads `$name` or calls `$name('x')`, where every
 *   store holds a string or a function that names the store, so that the output tells a rune call
 *   (`x`) from a subscription (`state x`, `global state x`). The expected output is computed from
 *   what the model says about each reference: the declaration that the store is read from, a global
 *   reference, or a rune.
 * - The other cases have the diagnostics of the model: `compile-error` with its error code,
 *   `compile-warning` or `compile` with its warnings.
 *
 * The syntax trees are those of `svelte/compiler` `parse` and of acorn: only the parsers are taken
 * from the reference. The script fails when a hypothesis of the theorems (`apart`, `initsOk`) is
 * false for an input.
 *
 * Not generated, because the reference deviates (sec-annex-f): store names that are not an
 * *IdentifierName* (`$1foo`); a store subscription that is an argument of a rune call in the module
 * script, or its first token; `{#each $items as items}`; `$C` in the body of a class expression
 * named `C`; a `var` declaration in a block that a rune call initializes; a store in the discriminant
 * of a `switch` statement whose cases declare the store name. Three more deviations are not in Annex F
 * yet: a `svelte-ignore` comment does not suppress `store_rune_conflict`; a `let:` directive of a
 * component does not shadow the store name outside the elements and blocks of the content
 * (`<Foo let:a>{$a}</Foo>`); and the server output of a default value of a snippet parameter or of an
 * each pattern reads a global variable `$a` (`{#snippet s(x = $a)}`).
 *
 *   node tools/lean-packages/03-scoping-04.js [--check]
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

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const KEY = '90-formal-pkg-03-scoping-04';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

const DECLARED = 'store.sub.declared-store';
const UNDECLARED_RUNE = 'store.sub.rune-name-undeclared';
const DECLARED_RUNE = 'store.sub.rune-name-declared';
const BY_RUNE = 'store.sub.rune-declared-by-rune';
const DERIVED = 'store.sub.derived-import';
const FALSE = 'store.sub.runes-false';
const GLOBAL = 'store.sub.global';
const SCOPED = 'store.sub.scoped';
const MODULE_SCRIPT = 'store.sub.module-script';
const MODULE_FILE = 'store.sub.module-file';
const CONFLICT = 'store.sub.rune-conflict';

/** The files of the probe tests. */
const STORES = `import { readable } from 'svelte/store';

/** A store that holds a string. */
export const text = (name) => readable(name);
/** A store that holds a function; a rune called with the same argument returns the argument. */
export const call = (name) => readable((x) => \`\${name} \${x}\`);
`;
/** The module of an import: a store as the default export, a named export and the namespace. */
const EXPORTS = `import { call, text } from './stores.js';

export default call('default');
export const named = call('named');
export const word = text('word');
export const subscribe = call('namespace').subscribe;
`;

/**
 * `probes`: [the reference `$name`, the output for a rune, whether the store holds a function].
 * `values`: the name that the store of a declaration has, by the name of the declaration (default:
 * that name). With `initializers`, that name is the argument of the call of `text` that follows the
 * declaration that the model gives.
 * @typedef {{ name: string, spec: string[], description: string, source: string, options?: any,
 *   module?: boolean, files?: Record<string, string>, globals?: Record<string, 'call' | 'text'>,
 *   probes?: Array<[string, string?]>, values?: Record<string, string>, initializers?: boolean }} Case
 */
/** @type {Case[]} */
const cases = [];
const add = (/** @type {Case} */ c) => cases.push(c);
const RUNES = { runes: true };
const OFF = { runes: false };

const script = (/** @type {string} */ s, attrs = '') => `<script${attrs}>\n${s.trim().split('\n').map((l) => (l ? `\t${l}` : l)).join('\n')}\n</script>\n`;
const mod = (/** @type {string} */ s) => script(s, ' module');
/** The markup of the probes: `$a` is read, `$a(` is called with `'x'`. */
const show = (/** @type {string[]} */ ps) => ps.map((p) => `\n<p>{${p.endsWith('(') ? `${p}'x')` : p}}</p>`).join('') + '\n';

// ---- which store, or a rune ----------------------------------------------------------------------

add({
	name: 'declared-instance',
	spec: [DECLARED],
	description: 'every form of declaration of the instance script, read in the script and in the template',
	source:
		script(`
import { text } from './stores.js';
import * as ns from './exports.js';
import { word } from './exports.js';
import { word as renamed } from './exports.js';
let { prop = text('prop'), other: alias = text('alias') } = $props();
const c = text('c');
let l = text('l');
var v = text('v');
{
	var nested = text('nested');
}
const { o, p: [q] } = { o: text('o'), p: [text('q')] };
function f() {}
f.subscribe = text('f').subscribe;
class K {
	static subscribe = text('K').subscribe;
}
const all = [$word, $renamed, $prop, $alias, $c, $l, $v, $nested, $o, $q, $f, $K, typeof $ns].join();
`) + `\n<p>{all}</p>${show(['$word', '$renamed', '$prop', '$alias', '$c', '$l', '$v', '$nested', '$o', '$q', '$f', '$K'])}`,
	probes: [['$word'], ['$renamed'], ['$prop'], ['$alias'], ['$c'], ['$l'], ['$v'], ['$nested'], ['$o'], ['$q'], ['$f'], ['$K']],
	values: { renamed: 'word' }
});
add({
	name: 'declared-module',
	spec: [DECLARED],
	description: 'every form of declaration of the module script, read in the instance script and in the template',
	source:
		mod(`
import { text } from './stores.js';
import standard, { word } from './exports.js';
export const c = text('c');
let l = text('l');
for (var v of [text('v')]);
const [q] = [text('q')];
function f() {}
f.subscribe = text('f').subscribe;
class K {
	static subscribe = text('K').subscribe;
}
`) +
		'\n' +
		script(`const all = [$word, $c, $l, $v, $q, $f, $K].join();`) +
		`\n<p>{all}</p>${show(['$standard(', '$word', '$c', '$l', '$v', '$q', '$f', '$K'])}`,
	probes: [['$standard('], ['$word'], ['$c'], ['$l'], ['$v'], ['$q'], ['$f'], ['$K']],
	values: { standard: 'default' }
});

add({
	name: 'declared-implicit',
	spec: [DECLARED],
	description: 'the implicit declaration of a reactive statement, in legacy mode',
	source: script(`import { text } from './stores.js';\n$: count = text('count');`) + show(['$count']),
	options: OFF,
	probes: [['$count']]
});
add({
	name: 'declared-twice',
	spec: [DECLARED],
	description: 'the last of several var declarators, and the declaration of the instance script instead of that of the module script',
	source:
		mod(`import { text } from './stores.js';\nconst both = text('module');`) +
		'\n' +
		script(`var again = text('first');\nvar again = text('last');\nconst both = text('instance');`) +
		show(['$again', '$both']),
	probes: [['$again'], ['$both']],
	initializers: true
});
add({
	name: 'declared-places',
	spec: [DECLARED],
	description: 'the expressions of blocks and tags of the template',
	source:
		script(`import { text } from './stores.js';\n${[...'abcdefghijk'].map((n) => `const ${n} = text('${n}');`).join('\n')}`) +
		`
{#if $a}<p>{$a}</p>{:else}{/if}
{#each [$b] as x}<p>{x}</p>{/each}
{#each [] as x}{x}{:else}<p>{$c}</p>{/each}
{#key $d}<p>{$d}</p>{/key}
{#if true}{@const x = $e}<p>{x}</p>{/if}
{#if true}{const x = $f}<p>{x}</p>{/if}
{@html '<p>' + $i + '</p>'}
{#snippet s(x, y)}<p>{x}</p><p>{y}</p>{/snippet}
{@render s($g, $h)}
<svelte:element this={$j && 'p'}>{(() => $j)()}</svelte:element>
<p>{\`\${$k}\`}</p>
`,
	probes: [...'abcdefighjk'].map((n) => [`$${n}`])
});

add({
	name: 'rune-undeclared',
	spec: [UNDECLARED_RUNE],
	description: 'rune names whose store names are declared only inside functions and blocks',
	source:
		script(`
let state$ = $state('a');
let derived$ = $derived(state$ + 'b');
let raw = $state.raw('c');
let by = $derived.by(() => raw + 'd');
let { p = 'e' } = $props();
const tracking = $effect.tracking();
function f(props) {
	let state = 'f', derived = state;
	{
		const effect = derived;
		return effect + props;
	}
}
`) + `\n{#each ['i'] as state}<p>{state$} {derived$} {raw} {by} {p} {tracking} {f('g')} {state}</p>{/each}\n`,
	probes: [['$state', 'a ab c cd e false fg i']]
});

add({
	name: 'rune-undeclared-other',
	spec: [UNDECLARED_RUNE],
	description: 'the other rune names, which are no undeclared lowercase stores',
	source: `<svelte:options customElement="x-scoping" />\n\n${script(`
let { value = $bindable(1) } = $props();
const element = () => $host();
$inspect(value);
`)}\n<p>{value} {element}</p>\n`,
	options: { runes: true, customElement: true }
});

const NAMES = ['state', 'derived', 'effect', 'props', 'bindable', 'inspect', 'host'];
/** The forms of a declaration of a store, in the order in which the runes take them. @type {Record<string, (n: string) => string>} */
const FORMS = {
	const: (n) => `const ${n} = call('${n}');`,
	let: (n) => `let ${n} = call('${n}');`,
	var: (n) => `var ${n} = call('${n}');`,
	function: (n) => `function ${n}() {}\n${n}.subscribe = call('${n}').subscribe;`,
	class: (n) => `class ${n} {\n\tstatic subscribe = call('${n}').subscribe;\n}`,
	named: (n) => `import { named as ${n} } from './exports.js';`,
	standard: (n) => `import ${n} from './exports.js';`
};
const IMPORTED = /** @type {Record<string, string>} */ ({ named: 'named', standard: 'default' });
for (const [key, shift, where] of /** @type {Array<[string, number, string]>} */ ([['a', 0, ''], ['b', 3, ''], ['module', 5, ' of the module script']])) {
	const forms = Object.keys(FORMS);
	const of = (/** @type {number} */ i) => forms[(i + shift) % forms.length];
	const decls = `import { call } from './stores.js';\n${NAMES.map((n, i) => FORMS[of(i)](n)).join('\n')}`;
	const use = `const all = [${NAMES.map((n) => `$${n}('y')`).join(', ')}].join();`;
	add({
		name: `rune-declared-${key}`,
		spec: [DECLARED_RUNE],
		description: `every rune name with the declarations ${NAMES.map((n, i) => `${of(i)} ${n}`).join(', ')}${where}`,
		source: (where ? `${mod(decls)}\n${script(use)}` : script(`${decls}\n${use}`)) + `\n<p>{all}</p>${show(NAMES.map((n) => `$${n}(`))}`,
		probes: NAMES.map((n) => [`$${n}(`, 'x']),
		values: Object.fromEntries(NAMES.map((n, i) => [n, IMPORTED[of(i)] ?? n]))
	});
}
add({
	name: 'rune-declared-prop',
	spec: [DECLARED_RUNE],
	description: 'props with the names of runes, declared by $props() destructuring',
	source:
		script(`
import { call } from './stores.js';
let { state = call('state'), other: derived = call('derived'), n: effect = call('effect') } = $props();
`) + show(['$state(', '$derived(', '$effect(']),
	probes: [['$state(', 'x'], ['$derived(', 'x'], ['$effect(', 'x']]
});
add({
	name: 'rune-declared-var-last',
	spec: [DECLARED_RUNE, BY_RUNE],
	description: 'the last of several var declarators of a name decides between a store and a rune',
	source:
		script(`
import { call } from './stores.js';
var state = call('first');
var state = $state('a');
var derived = $state('b');
var derived = call('derived');
let kept = $state('x');
`) + `\n<p>{kept}</p>\n<p>{state}</p>\n<p>{$derived('x')}</p>\n`,
	probes: [['$state', 'x</p>\n<p>a'], ['$derived(', 'x']]
});

add({
	name: 'by-rune-same',
	spec: [BY_RUNE],
	description: 'store names that the rune of the same name declares, and $props() for the name props',
	source:
		script(`
let state = $state('a');
let other = $state('x');
let derived = $derived.by(() => state + 'b');
let another = $derived('x');
let props = $props();
`) + `\n<p>{other}</p>\n<p>{another}</p>\n<p>{state} {derived} {typeof props}</p>\n`,
	probes: [['$state', 'x'], ['$derived', 'x'], ['$props', 'a ab object']]
});
add({
	name: 'by-rune-other',
	spec: [BY_RUNE],
	description: 'store names that another rune declares, and a destructuring $props() with the name props',
	source:
		script(`
let { props = 'p' } = $props();
let state = $derived('a');
let derived = $state.raw('b');
let effect = $state('c');
const all = $derived(state + derived + effect);
`) + `\n<p>{$effect.tracking() !== undefined}</p>\n<p>{props} {all}</p>\n`,
	probes: [['$effect', 'true'], ['$props', 'p abc']]
});
add({
	name: 'by-rune-id',
	spec: [BY_RUNE],
	description: 'a store name that $props.id() declares',
	source: script(`
const state = $props.id();
let value = $state('x');
`) + `\n<p>{value}</p>\n<p>{typeof state}</p>\n`,
	probes: [['$state', 'x'], ['$props', 'string']]
});

add({
	name: 'by-rune-module',
	spec: [BY_RUNE],
	description: 'store names that a rune declares in the module script, with the runes in the instance script and in the template',
	source:
		mod(`let state = $state('a');\nlet derived = $state.raw('b');`) +
		'\n' +
		script(`let value = $state('x');\nlet twice = $derived(value + state);`) +
		`\n<p>{value}</p>\n<p>{twice} {derived}</p>\n`,
	probes: [['$state', 'x'], ['$derived', 'xa b']]
});

add({
	name: 'derived-import',
	spec: [DERIVED],
	description: 'derived imported from svelte/store, with the rune $derived',
	source: script(`
import { derived, readable } from 'svelte/store';
let a = $state('x');
let b = $derived(a);
const c = derived(readable('y'), (v) => v);
`) + `\n<p>{b}</p>\n<p>{$c}</p>\n`,
	probes: [['$derived', 'x'], ['$c']],
	values: { c: 'y' }
});
for (const [key, imp, what] of [
	['alias', `import { readable as derived } from 'svelte/store';`, 'another export of svelte/store'],
	['namespace', `import * as derived from 'svelte/store';`, 'the namespace of svelte/store']
])
	add({
		name: `derived-import-${key}`,
		spec: [DERIVED],
		description: `${what} imported as derived, with the rune $derived`,
		source: `${mod(imp)}\n${script(`let b = $derived('x');`)}\n<p>{b}</p>\n<p>{typeof derived}</p>\n`,
		probes: [['$derived', key === 'alias' ? 'x</p>\n<p>function' : 'x</p>\n<p>object']]
	});
add({
	name: 'derived-import-other',
	spec: [DERIVED],
	description: 'derived imported from other modules is a store, also when it re-exports svelte/store',
	source: script(`import { derived } from './svelte/store.js';`) + show(['$derived(']),
	files: { 'svelte/store.js': `import { call } from '../stores.js';\n\nexport { readable } from 'svelte/store';\nexport const derived = call('derived');\n` },
	probes: [['$derived(', 'x']]
});

add({
	name: 'runes-false-global',
	spec: [FALSE],
	description: 'with runes: false, undeclared rune names and lowercase names are global stores',
	source: script(`import './globals.js';\nconst all = [${NAMES.map((n) => `$${n}('y')`).join(', ')}].join();`) + `\n<p>{all}</p>${show([...NAMES.map((n) => `$${n}(`), '$scopingLower', '$ScopingUpper'])}`,
	options: OFF,
	globals: { ...Object.fromEntries(NAMES.map((n) => [n, 'call'])), scopingLower: 'text', ScopingUpper: 'text' },
	probes: [...NAMES.map((n) => /** @type {[string, string]} */ ([`$${n}(`, 'x'])), ['$scopingLower'], ['$ScopingUpper']]
});
add({
	name: 'runes-false-declared',
	spec: [FALSE],
	description: 'with <svelte:options runes={false} />, declared rune names are stores, not globals and not runes',
	source: `<svelte:options runes={false} />\n\n${script(`import './globals.js';\nimport derived from './exports.js';\nimport { call } from './stores.js';\nconst state = call('state');`)}${show(['$state(', '$derived(', '$effect('])}`,
	globals: { state: 'call', derived: 'call', effect: 'call' },
	probes: [['$state(', 'x'], ['$derived(', 'x'], ['$effect(', 'x']],
	values: { derived: 'default' }
});

add({
	name: 'global-store',
	spec: [GLOBAL],
	description: 'undeclared names that start with another character than a to z are global stores',
	source: script(`import './globals.js';\nconst all = [$ScopingFoo, $_scoping].join();`) + `\n<p>{all}</p>${show(['$ScopingFoo', '$_scoping', '$\u00e9scoping', '$ZScoping'])}`,
	options: RUNES,
	globals: { ScopingFoo: 'text', _scoping: 'text', '\u00e9scoping': 'text', ZScoping: 'text' },
	probes: [['$ScopingFoo'], ['$_scoping'], ['$\u00e9scoping'], ['$ZScoping']]
});

add({
	name: 'module-file-global',
	spec: [MODULE_FILE],
	description: 'in a module, a dollar reference whose store name is not declared at the top level is a global reference',
	source: `export function read(scopingB) {\n\tlet scopingC = scopingB;\n\treturn [$scopingA, $scopingB, $ScopingC, typeof $scopingC].join();\n}\n`,
	module: true
});

// ---- errors ---------------------------------------------------------------------------------------

/** [key, description, source, options?] @param {string} prefix @param {string[]} spec @param {Array<[string, string, string, any?]>} rows @param {boolean} [module] */
function group(prefix, spec, rows, module) {
	for (const [key, description, source, options] of rows) add({ name: `${prefix}-${key}`, spec, description, source, options, module });
}

group('global-error', [GLOBAL], [
	['script', 'an undeclared lowercase name in a function of the instance script', script('const f = () => $a;')],
	['template', 'an undeclared lowercase name in the template, with runes: true', '<p>{$z}</p>\n', RUNES],
	['nested', 'a lowercase name that is declared only in another function', `${script('function f(zeta) {\n\treturn zeta;\n}')}\n<p>{$zeta} {f()}</p>\n`],
	['module', 'an undeclared lowercase name in the module script', mod('export const f = () => $foo;')]
]);

const S = script(`import { writable } from 'svelte/store';\nconst a = writable(1);`);
const within = (/** @type {string} */ s) => script(`import { writable } from 'svelte/store';\nconst a = writable(1);\n${s}`);
group('scoped', [SCOPED], [
	['parameter', 'a function parameter', within('function f(a) {\n\treturn $a;\n}')],
	['pattern', 'a name of a pattern of a parameter of an arrow function, from an inner function', within('const f = ({ b: [a] }) => () => $a;')],
	['variable', 'a variable of a function that is declared after the reference', within('function f() {\n\t$a;\n\tlet a;\n}')],
	['var', 'a var declaration in a block of a function', within('function f() {\n\t{\n\t\tvar a;\n\t}\n\treturn $a;\n}')],
	['block', 'a const of a block at the top level', within('{\n\tconst a = 1;\n\tconsole.log($a);\n}')],
	['function-name', 'the name of a function expression', within('const f = function a() {\n\treturn $a;\n};')],
	['catch-clause', 'the parameter of a catch clause', within('try {\n} catch (a) {\n\tconsole.log($a);\n}')],
	['for-of', 'the declaration of a for-of statement', within('for (const a of []) console.log($a);')],
	['template-function', 'a parameter of a function of the template, in legacy mode', `${S}\n<button on:click={(a) => $a}>x</button>\n`, OFF],
	['each', 'an each item', `${S}\n{#each [1] as a}{$a}{/each}\n`],
	['each-pattern', 'a name of the pattern of an each block, in a nested block', `${S}\n{#each [{}] as { a }}{#if true}<p title={$a}></p>{/if}{/each}\n`],
	['each-index', 'an each index, in the key', `${S}\n{#each [1] as b, a ($a)}{b}{/each}\n`],
	['snippet', 'a snippet parameter', `${S}\n{#snippet s(a)}{$a}{/snippet}\n`],
	['snippet-name', 'the name of a snippet block in an element', `${S}\n<div>{#snippet a()}{/snippet}{$a}</div>\n`],
	['const', 'a {@const} tag', `${S}\n{#if true}{@const a = 1}{$a}{/if}\n`],
	['declaration', 'a declaration tag', `${S}\n{#if true}{let a = 1}{$a}{/if}\n`],
	['then', 'a {:then} value', `${S}\n{#await 1 then a}{$a}{/await}\n`],
	['catch', 'a {:catch} value', `${S}\n{#await 1}{:catch a}{$a}{/await}\n`],
	['let', 'a let: directive of a component, in an element of its content', `${script(`import { writable } from 'svelte/store';\nimport Foo from './Foo.svelte';\nconst a = writable(1);`)}\n<Foo let:a><p>{$a}</p></Foo>\n`, OFF],
	['let-element', 'a let: directive of an element, in its own start tag', `${script(`import { writable } from 'svelte/store';\nimport Foo from './Foo.svelte';\nconst a = writable(1);`)}\n<Foo><p slot="s" let:a title={$a}></p></Foo>\n`, OFF],
	['module-declared', 'a store of the module script that an each item shadows', `${mod(`import a from './a.js';`)}\n{#each [1] as a}{$a}{/each}\n`],
	['uppercase', 'an undeclared name that a parameter shadows', `${script('const f = (Foo) => $Foo;')}\n`],
	['rune-name', 'a rune name that is a store and that a parameter shadows', `${script(`import state from './state.js';\nconst f = (state) => $state;`)}\n`],
	['second', 'the second reference of a name', `${S}\n{$a}{#each [1] as a}{$a}{/each}\n`]
]);
const inEach = (/** @type {string} */ s) => `${S}\n{#each [1] as a (a)}${s}{/each}\n`;
group('scoped-place', [SCOPED], [
	['attribute', 'an attribute, in a quoted value', inEach('<p title="x{$a}"></p>')],
	['attribute-shorthand', 'a shorthand attribute of a component', `${script(`import { writable } from 'svelte/store';\nimport Foo from './Foo.svelte';\nconst a = writable(1);`)}\n{#each [1] as a}<Foo {$a} />{/each}\n`],
	['spread', 'a spread attribute', inEach('<p {...$a}></p>')],
	['event', 'a function of an event attribute', inEach('<button onclick={() => $a}>x</button>')],
	['use', 'the name of a use: directive', inEach('<p use:$a></p>')],
	['transition', 'the name of a transition: directive', inEach('<p transition:$a></p>')],
	['animate', 'the name of an animate: directive', inEach('<p animate:$a></p>')],
	['class', 'the value of a class: directive', inEach('<p class:b={$a}></p>')],
	['style', 'a shorthand style: directive', inEach('<p style:$a></p>')],
	['bind', 'the expression of a bind: directive', inEach('<input bind:value={$a} />')],
	['html', 'an {@html} tag', inEach('{@html $a}')],
	['render', 'a {@render} tag', inEach('{@render $a()}')],
	['attach', 'an {@attach} tag', inEach('<p {@attach $a}></p>')],
	['debug', 'a {@debug} tag', inEach('{@debug $a}')],
	['if', 'the test of an if block', inEach('{#if $a}{/if}')],
	['key', 'the expression of a key block', inEach('{#key $a}{/key}')],
	['await', 'the expression of an await block', inEach('{#await $a}{/await}')]
]);

add({
	name: 'scoped-outside',
	spec: [SCOPED, DECLARED],
	description: 'references outside the scopes that declare the store name, and a shadowing in a sibling scope, are accepted',
	source:
		within(`function f(b = $a) {
	const g = (a) => a;
	{
		let a = 1;
		void a;
	}
	return g($a) + b + ((c) => $a + c)(1);
}`) +
		`\n{#each [$a] as b}{#each [1] as a}{a}{/each}{$a}{b}{:else}{$a}{/each}\n{#snippet s(a)}{a}{/snippet}\n{@render s($a)}{f()}\n{#await $a then a}{a}{:catch b}{$a}{b}{/await}\n{#if $a}{@const b = $a}{b}{/if}\n`
});

add({
	name: 'scoped-let-slot',
	spec: [SCOPED],
	description: 'the let: directive of a component does not shadow the store name in its start tag and in the content for a named slot',
	source: `${script(`import { writable } from 'svelte/store';\nimport Foo from './Foo.svelte';\nconst a = writable(1);`)}\n<Foo let:a x={$a}>{a}<p slot="s" title={$a}>{$a}</p></Foo>\n`,
	options: OFF
});

group('module-script', [MODULE_SCRIPT], [
	['module-store', 'a store of the module script, in an exported function', mod(`import { writable } from 'svelte/store';\nconst count = writable(0);\nexport function f() {\n\treturn $count;\n}`)],
	['instance-store', 'a store of the instance script', `${mod('export const f = () => $count;')}\n${script(`import { writable } from 'svelte/store';\nconst count = writable(0);`)}`],
	['assignment', 'the target of an assignment', mod(`import count from './count.js';\nexport const f = () => {\n\t$count = 1;\n};`)],
	['global', 'a global store, with a reference in the template before it', `${mod('export const f = () => $Foo;')}\n<p>{$Foo}</p>\n`],
	['rune-name', 'a declared rune name that is no callee', mod(`import state from './state.js';\nexport const f = () => $state.value;`), RUNES],
	['runes-false', 'an undeclared rune name with runes: false', mod('export const f = () => $state;'), OFF]
]);
add({
	name: 'module-script-rune-callee',
	spec: [MODULE_SCRIPT, CONFLICT],
	description: 'a declared rune name that is the callee of a call is accepted in the module script, with the warning',
	source: `${mod(`import state from './state.js';\nexport const value = $state(0);\nexport const name = state;`)}`,
	options: RUNES
});

group('module-file', [MODULE_FILE], [
	['const', 'a constant of the module, in a function', `import { writable } from 'svelte/store';\n\nconst count = writable(0);\n\nexport function read() {\n\treturn $count;\n}\n`],
	['import', 'an import of the module, in a nested function', `import count from './count.js';\n\nexport const read = () => () => $count + 1;\n`],
	['function', 'an uppercase function of the module that a parameter shadows', `export function Store() {}\n\nexport const read = (Store) => [Store, $Store];\n`],
	['var', 'a var declaration in a block', `if (globalThis.x) {\n\tvar store = 1;\n}\n\nexport const read = () => [store, $store];\n`],
	['rune-name', 'declared rune names are accepted', `import { state } from './state.js';\n\nexport const derived = (x) => x + state;\n\nlet value = $state(derived(1));\nlet twice = $derived(value * 2);\n\nexport const read = () => twice;\n`]
], true);

// ---- warnings --------------------------------------------------------------------------------------

add({
	name: 'conflict',
	spec: [CONFLICT],
	description: 'one warning for each reference that is a callee or an argument of a call, in the scripts and in the template',
	source: `${mod('export const inspect = 1;')}\n${script(`
import { state, derived } from './state.js';
let { effect } = $props();
$state(0);
$state($derived, () => $effect?.(1));
console.log(\`\${$derived\`x\`}\`, $inspect);
`)}\n<p title={$effect(1)} style={state(derived, effect, $state)}></p>\n`
});
add({
	name: 'conflict-nested-var',
	spec: [CONFLICT],
	description: 'one warning for each reference in statements that contain var declarations',
	source: script(`
import state from './state.js';
var a = $state(1);
{
	var b = $state($state);
	for (var c of $state(2)) console.log(c);
}
console.log(a, b, state);
`)
});
add({
	name: 'conflict-none',
	spec: [CONFLICT],
	description: 'no warning: other parent nodes, names that are no runes, names that a rune declares, and undeclared names',
	source: `${script(`
import { state, count } from './state.js';
const derived = $derived(1);
const other = $derived(2);
$count(1);
console.log($count, [$state], ...$state, $state.x, $state.f(1), { $state }, new $state(), \`\${$state}\`, $state\`x\`, state, count);
$effect(() => {});
`)}\n<p title={$state}>{$state}{derived + other}</p>\n{#if $state}{$count(2)}{/if}\n`
});
add({
	name: 'conflict-ignored',
	spec: [CONFLICT],
	description: 'a svelte-ignore comment with another code does not suppress the warning',
	source: script(`
import state from './state.js';
// svelte-ignore state_referenced_locally
$state(0);
`)
});
add({
	name: 'conflict-runes-false',
	spec: [CONFLICT, FALSE],
	description: 'no warning when <svelte:options runes={false} /> is present',
	source: `<svelte:options runes={false} />\n\n${script(`import state from './state.js';\nconsole.log($state(0), state);`)}`
});

// ---- the model -------------------------------------------------------------------------------------

const seen = new Set();
const inputs = [];
for (const c of cases) {
	if (seen.has(c.name)) throw new Error(`two cases have the name ${c.name}`);
	seen.add(c.name);
	try {
		inputs.push(c.module ? { module: await moduleInput(c.source) } : extInput(convert(c.source, c.options ?? {}), c.source));
	} catch (e) {
		throw new Error(`${c.name}: ${/** @type {any} */ (e).message}`);
	}
}
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['check-stores'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 29 }));

const q = (/** @type {any} */ v) => JSON.stringify(v);
/** The value of the store `name` in the output of a probe. */
const value = (/** @type {string} */ probe, /** @type {string} */ name) => (probe.endsWith('(') ? `${name} x` : name);

/** The output of a component of a probe test. @param {Case} c @param {any} r */
function expected(c, r) {
	const lines = (c.probes ?? []).map(([probe, rune]) => {
		const name = probe.replace('(', '');
		const kinds = [...new Set(r.references.filter((/** @type {any} */ x) => x.name === name).map((/** @type {any} */ x) => q(x.meaning)))];
		if (kinds.length !== 1) throw new Error(`${c.name}: ${name} has ${kinds.length} meanings`);
		const m = JSON.parse(kinds[0]);
		if (m.kind === 'rune' && rune !== undefined) return rune;
		if (m.kind !== 'store') throw new Error(`${c.name}: ${name} is a ${m.kind}`);
		if (c.initializers) {
			const call = /** @type {RegExpExecArray} */ (/text\('(\w+)'\)/.exec(c.source.slice(m.at.start ?? m.at[0])));
			return value(probe, call[1]);
		}
		return value(probe, m.at ? (c.values?.[m.name] ?? m.name) : `global ${m.name}`);
	});
	if (/<p>\{all\}<\/p>/.test(c.source)) {
		const list = /** @type {RegExpMatchArray} */ (c.source.match(/const all = \[(.*)\]\.join/))[1].split(', ');
		lines.unshift(
			list
				.map((e) => {
					if (e.startsWith('typeof')) return 'function';
					const i = /** @type {any[]} */ (c.probes).findIndex(([p]) => p.replace('(', '') === e.replace(/\(.*/, ''));
					return e.includes('(') ? lines[i].replace(/x$/, 'y') : lines[i];
				})
				.join()
		);
	}
	return lines.map((l) => `<p>${l}</p>`).join('\n');
}

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, Record<string, number>>} */
const stats = {};
cases.forEach((c, i) => {
	const r = outs[i];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	if (!r.hypotheses.apart || r.hypotheses.initsOk === false) throw new Error(`${c.name}: a hypothesis is false: ${q(r.hypotheses)}`);
	const of = (/** @type {string} */ s) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === s);
	const errors = [...new Set(of('error').map((/** @type {any} */ d) => d.code))];
	const warnings = of('warning').map((/** @type {any} */ d) => d.code).sort();
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const runtime = c.probes !== undefined || c.name === 'module-file-global';
	if (runtime && errors.length) throw new Error(`${c.name}: the model rejects the probe: ${errors}`);
	const kind = errors.length ? 'compile-error' : runtime ? 'runtime' : warnings.length ? 'compile-warning' : 'compile';
	for (const s of c.spec) ((stats[s] ??= {})[kind] = (stats[s][kind] ?? 0) + 1);

	const fields = [`kind: '${kind}'`];
	if (c.options) fields.push(`compileOptions: ${q(c.options).replace(/"(\w+)":/g, ' $1: ').replace('}', ' }')}`);
	let head = '';
	if (kind === 'compile-error') fields.push(`error: { code: '${errors[0]}' }`);
	else if (!runtime) fields.push(`warnings: ${q(warnings)}`);
	else if (c.module) {
		fields.push(
			`test({ assert, module }) {\n\t\tcheck(assert, module);\n\t}`,
			`testServer({ assert, module }) {\n\t\tcheck(assert, module);\n\t}`
		);
		head = `
function check(assert, module) {
	const names = ['$scopingA', '$scopingB', '$ScopingC'];
	try {
		for (const name of names) globalThis[name] = 'global ' + name;
		assert.equal(module.read('argument'), 'global $scopingA,global $scopingB,global $ScopingC,undefined');
	} finally {
		for (const name of names) delete globalThis[name];
	}
}
`;
	} else {
		fields.push(`html: ${q(expected(c, r))}`);
		if (c.globals) fields.push('isolate: true');
		files.set(`${c.name}/stores.js`, STORES);
		if (/exports\.js/.test(c.source)) files.set(`${c.name}/exports.js`, EXPORTS);
		for (const [f, text] of Object.entries(c.files ?? {})) files.set(`${c.name}/${f}`, text);
	}
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/03-scoping-04.js from the Lean model
// (formal/lean/SvelteStatic/Pkg03Scoping04*.lean, Annex D, \`check-stores\`). Do not edit: regenerate.
import { defineTest } from '#harness';
${head}
export default defineTest({
	spec: ${q(c.spec)},
	description: ${q(`${c.description} (generated from the Lean model)`)},
	${fields.join(',\n\t')}
});
`
	);
	if (c.globals)
		files.set(
			`${c.name}/globals.js`,
			`import { call, text } from './stores.js';\n\nObject.assign(globalThis, {\n${Object.entries(c.globals)
				.map(([n, f]) => `\t${n}: ${f}('global ${n}')`)
				.join(',\n')}\n});\n`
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
	const stale = list(OUT).filter((f) => !files.has(f));
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`wrote ${cases.length} tests to ${path.relative(ROOT, OUT)}`);
	if (stale.length) console.log(`files that this script did not write (remove them by hand):\n${stale.join('\n')}`);
	console.table(stats);
}
