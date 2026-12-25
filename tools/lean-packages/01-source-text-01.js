#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-01-source-text-01) for mode determination
 * (sec-mode-determination) and the `runes` option (options.runes, options.combine.runes-false-wins)
 * from the Lean model of the static semantics (formal/lean/SvelteStatic, `svelte-model check-mode`,
 * the functions that the theorems of Pkg01SourceText01*.lean are about).
 *
 * The mode is not an output of the compiler. Most tests therefore contain the statement
 * `$: y = x` at the top level of the instance script: legacy mode accepts it, and runes mode rejects
 * it with `legacy_reactive_statement_invalid` (mode.runes.reactive-statement). The other tests
 * contain a construct with a code that only one of the modes gives (`legacy_await_invalid`,
 * `bindable_invalid_location`).
 *
 * - default-*: components without an option, an `await` or a rune name;
 * - option-*: the option `true` and `false` with every kind of content;
 * - function-*: a function as the option; it throws unless its only argument is `{ filename }`;
 * - element-*: every value of `<svelte:options runes>` with every kind of compile option, one of
 *   them a function that throws when it is called;
 * - await-*, for-await-*: `await` in the instance script, the template, functions and the module
 *   script;
 * - rune-*, shadowed-*, store-*, derived-*, other-*: references to rune names, to parameters and
 *   stores with the same names, and to other names that start with `$`.
 *
 * lib/01-source-text-01.js runs the model. For every file the model also evaluates
 * the hypotheses of the theorems (`Ready`, `ModuleApart`) and `initsOk`; the script fails if one is
 * false.
 *
 * Not generated, because the reference deviates: a `for await` statement at the top level of the
 * instance script of a legacy component, and a class expression named like a rune (Annex F); a
 * `var` declaration in a block that a rune call initializes (`if (a) { var state = $state(0) }`
 * with `$state` elsewhere), and the discriminant of a `switch` statement whose cases declare the
 * name that it reads.
 *
 *   node tools/lean-packages/01-source-text-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { runMode } from './lib/01-source-text-01.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-01-source-text-01';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

const RUNES = ['state', 'derived', 'effect', 'props', 'bindable', 'inspect', 'host'];
const ASYNC = { experimental: { async: true } };

/**
 * `runes`: the option as a Boolean, or the source text of a function; `label`: whether the instance
 * script has the statement `$: y = x`; `element`: the text of `<svelte:options>`;
 * `ts`: whether the instance script has `lang="ts"`.
 * @typedef {{ module?: string, instance?: string, template?: string, element?: string, label?: boolean, ts?: boolean }} Part
 * @typedef {Part & { name: string, runes?: boolean | string, options?: any, child?: Part, files?: Record<string, string>, spec: string[], description: string }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {Case} c */
const add = (c) => cases.push(c);

const STORES = `import { writable } from 'svelte/store';

/** Stores with the names of the runes. */
${RUNES.map((r) => `export const ${r} = writable(0);`).join('\n')}
export const count = writable(0);
`;

/** @param {Part} p */
function source(p) {
	const label = p.label ?? true;
	const body = [label ? 'let x = 0, y;' : '', p.instance ?? '', label ? '$: y = x;' : ''].filter(Boolean).join('\n');
	const script = (/** @type {string} */ attrs, /** @type {string} */ s) => `<script${attrs}>\n${s.replace(/^(?=.)/gm, '\t')}\n</script>\n\n`;
	return (p.element ? `${p.element}\n\n` : '') + (p.module ? script(' module', p.module) : '') + (body ? script(p.ts ? ' lang="ts"' : '', body) : '') + `${p.template ?? '<p>text</p>'}\n`;
}

/** The function option that returns `value` when it is called as mode.option-function says. */
const fn = (/** @type {string} */ value) =>
	`(...args) => {
			if (args.length !== 1 || Object.keys(args[0]).join() !== 'filename' || !/\\.svelte$/.test(args[0].filename)) {
				throw new Error('the option was not called with { filename }');
			}
			return ${value};
		}`;
const THROWS = `() => {
			throw new Error('the option was called');
		}`;

// ---- mode.default-legacy -----------------------------------------------------------------------
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['label', {}, 'a labeled statement'],
	['function', { instance: 'async function f() {}' }, 'an async function without await'],
	['module', { module: 'export const a = 1;', template: '{a}' }, 'a module script'],
	['template', { instance: 'let list = [1];', template: '{#each list as i}<p>{i}</p>{/each}\n<button on:click={() => (x += 1)}>{y}</button>' }, 'blocks and an on: directive'],
	['property', { instance: 'const o = { $state: 1, $derived() {} };', template: '{o.$state}' }, 'property names that are rune names'],
	['string', { instance: "const s = '$state(0)';\n// $state(0) await", template: '<p title="$state">$derived await {s}</p>' }, 'rune names and await in a string, a comment and text']
]))
	add({ ...p, name: `default-${name}`, spec: ['mode.default-legacy'], description: `A component without a runes option, with ${what}` });

// ---- mode.option-true, mode.option-false, options.runes ----------------------------------------
/** @type {Array<[string, Part, any, string]>} */
const contents = [
	['plain', {}, {}, 'without a rune'],
	['rune', { instance: 'let s = $state(0);' }, {}, 'with a rune call'],
	['store', { instance: "import { state } from './stores.js';", template: '{$state}' }, {}, 'with a store named state'],
	['await', { instance: 'await 1;' }, ASYNC, 'with a top-level await']
];
for (const [name, p, options, what] of contents)
	for (const b of [true, false])
		add({ ...p, options, runes: b, name: `option-${b}-${name}`, spec: [`mode.option-${b}`, 'options.runes'], description: `runes: ${b} and a component ${what}` });

// ---- mode.option-function ----------------------------------------------------------------------
for (const [name, p, options, what] of contents)
	for (const v of ['true', 'false', 'undefined'])
		add({ ...p, options, runes: fn(v), name: `function-${v}-${name}`, spec: ['mode.option-function', 'options.runes'], description: `A runes function that returns ${v} and a component ${what}` });
{
	// the only two tests that evaluate components: `compile` tests compile main.svelte only
	const files = (/** @type {string} */ file) => `({ filename }) => filename.endsWith('${file}')`;
	const instance = "import Child from './Child.svelte';";
	const runes = { instance: 'let { a = 1 } = $props();', label: false };
	const spec = ['mode.option-function', 'options.runes'];
	add({ name: 'function-files-child', runes: files('Child.svelte'), instance, template: '<Child />', child: runes, spec, description: 'A runes function that returns true for the second component and false for the first' });
	add({ name: 'function-files-main', runes: files('main.svelte'), instance: `${instance}\n${runes.instance}`, template: '<Child />', label: false, child: {}, spec, description: 'A runes function that returns true for the first component and false for the second' });
}

// ---- mode.option-function-element, options.combine.runes-false-wins ----------------------------
for (const [name, attr] of [
	['true', 'runes={true}'],
	['boolean', 'runes'],
	['false', 'runes={false}']
])
	for (const [key, runes, what] of /** @type {Array<[string, boolean | string | undefined, string]>} */ ([
		['absent', undefined, 'no compile option'],
		['true', true, 'the compile option true'],
		['false', false, 'the compile option false'],
		['function', name === 'false' ? fn('true') : fn('false'), 'a function as the compile option'],
		['throws', THROWS, 'a function that throws as the compile option']
	]))
		add({
			name: `element-${name}-${key}`,
			element: `<svelte:options ${attr} />`,
			runes,
			spec: [...(typeof runes === 'string' ? ['mode.option-function-element'] : []), name === 'false' ? 'mode.option-false' : 'mode.option-true', 'options.combine.runes-false-wins'],
			description: `<svelte:options ${attr} /> and ${what}`
		});
add({ name: 'element-other-function', element: '<svelte:options namespace="html" />', runes: fn('true'), spec: ['mode.option-function'], description: '<svelte:options> without a runes attribute and a function as the compile option' });

// ---- mode.await-instance -----------------------------------------------------------------------
for (const [name, instance, what] of [
	['statement', 'await 1;', 'as a statement'],
	['initializer', 'const a = await 1;', 'in an initializer'],
	['block', '{\n\tawait 1;\n}', 'in a block'],
	['if', 'if (x) await 1;', 'in an if statement'],
	['if-test', 'if (await x) x = 1;', 'in the condition of an if statement'],
	['for', 'for (const i of await [1]) x += i;', 'in the head of a for statement'],
	['while', 'while (x) {\n\tawait 1;\n}', 'in a while statement'],
	['switch', 'switch (x) {\n\tcase 1:\n\t\tawait 1;\n}', 'in a switch statement'],
	['try', 'try {\n\tawait 1;\n} catch {}', 'in a try statement'],
	['argument', 'console.debug([{ a: `${await 1}` }]);', 'in a template literal in an argument'],
	['class', 'class A {\n\t[await 1] = 1;\n}', 'in a computed key of a class'],
	['label', '$: z = await x;\nlet z;', 'in a reactive statement']
])
	for (const label of [true, false])
		add({ name: `await-instance-${name}${label ? '' : '-only'}`, instance: label ? instance : `let x = 0;\n${instance}`, label, options: ASYNC, spec: ['mode.await-instance'], description: `await at the top level of the instance script, ${what}` });

// ---- mode.await-template -----------------------------------------------------------------------
for (const [name, template] of [
	['tag', '{await x}'],
	['nested', '{[1, { a: await x }].length}'],
	['attribute', '<p title={await x}></p>'],
	['attribute-text', '<p title="a{await x}b"></p>'],
	['spread', '<p {...await x}></p>'],
	['class', '<p class:a={await x}></p>'],
	['style', '<p style:color={await x}></p>'],
	['if', '{#if await x}a{/if}'],
	['else-if', '{#if x}a{:else if await x}b{/if}'],
	['in-if', '{#if x}<b>{await x}</b>{/if}'],
	['each', '{#each await x as i}{i}{/each}'],
	['key', '{#key await x}a{/key}'],
	['await', '{#await await x then v}{v}{/await}'],
	['html', '{@html await x}'],
	['const', '{#if x}{@const a = await x}{a}{/if}'],
	['snippet', '{#snippet s()}{await x}{/snippet}\n{@render s()}'],
	['component', '<svelte:element this={await x} />'],
	['prop', '{#if x}<svelte:self a={await x} />{/if}'],
	['on', '<p on:click={await x}></p>'],
	['each-key', '{#each [1] as i (await x)}{i}{/each}'],
	['each-default', '{#each [{}] as { a = await x }}{a}{/each}'],
	['then', '{#await 1 then v}{await v}{/await}'],
	['then-default', '{#await {} then { a = await x }}{a}{/await}'],
	['catch', '{#await 1 catch e}{await e}{/await}'],
	['render', '{#snippet s(a)}{a}{/snippet}\n{@render s(await x)}'],
	['head', '<svelte:head><title>{await x}</title></svelte:head>'],
	['textarea', '<textarea>{await x}</textarea>'],
	['class-key', '{class { [await x] = 1 }}'],
	['argument', '{(() => 1)(await x)}']
])
	// the reference accepts an await in a key or in a default value in every mode, and generates code that does not parse
	for (const label of /-(key|default)$/.test(name) ? [true] : [true, false])
		add({ name: `await-template-${name}${label ? '' : '-only'}`, instance: label ? '' : 'let x = 0;', template, label, options: ASYNC, spec: ['mode.await-template'], description: `await in the template: ${template}` });

// ---- mode.await-in-function --------------------------------------------------------------------
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['function', { instance: 'async function f() {\n\tawait 1;\n}' }, 'an async function'],
	['expression', { instance: 'const f = async function () {\n\tif (x) await 1;\n};' }, 'an async function expression'],
	['arrow', { instance: 'const f = async () => await 1;' }, 'an async arrow function'],
	['method', { instance: 'const o = {\n\tasync m() {\n\t\tawait 1;\n\t}\n};' }, 'a method of an object'],
	['class', { instance: 'class A {\n\tasync m() {\n\t\tawait 1;\n\t}\n\tf = async () => await 1;\n}' }, 'a method and a field of a class'],
	['generator', { instance: 'async function* f() {\n\tyield await 1;\n}' }, 'an async generator'],
	['nested', { instance: 'function f() {\n\treturn async () => {\n\t\tawait 1;\n\t};\n}' }, 'a function in a function'],
	['class-in-function', { instance: 'const f = async () => class {\n\t[await 1] = 1;\n};' }, 'a computed key of a class in a function'],
	['template-method', { template: '{typeof { async m() { await x; } }}' }, 'a method in an expression tag'],
	['iife', { instance: '(async () => {\n\tawait 1;\n})();' }, 'a function that is called immediately'],
	['module', { module: 'export async function f() {\n\tawait 1;\n}' }, 'a function of the module script'],
	['handler', { template: '<button onclick={async () => await x}>a</button>' }, 'an event attribute'],
	['directive', { template: '<button on:click={async () => {\n\tawait x;\n}}>a</button>' }, 'an on: directive'],
	['tag', { template: '{typeof (async () => await x)}' }, 'an expression tag'],
	['each', { template: '{#each [1] as i}<button on:click={async () => await i}>a</button>{/each}' }, 'an each block']
]))
	for (const options of [{}, ASYNC])
		add({ ...p, name: `await-function-${name}${options === ASYNC ? '-async' : ''}`, options, spec: ['mode.await-in-function'], description: `await in ${what}${options === ASYNC ? ', with experimental.async' : ''}` });

// ---- mode.await-module-script ------------------------------------------------------------------
for (const [name, module] of [
	['statement', 'await 1;'],
	['export', 'export const a = await 1;'],
	['block', 'if (1) {\n\tawait 1;\n}']
])
	add({ name: `await-module-${name}`, module, options: ASYNC, spec: ['mode.await-module-script'], description: `await at the top level of the module script: ${module.split('\n')[0]}` });
add({ name: 'await-module-and-template', module: 'await 1;', template: '{await x}', options: ASYNC, spec: ['mode.await-template'], description: 'await in the module script and in the template' });

// ---- mode.for-await ----------------------------------------------------------------------------
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['function', { instance: 'async function f() {\n\tfor await (const i of [1]) x += i;\n}' }, 'an async function of the instance script'],
	['arrow', { instance: 'const f = async () => {\n\tfor await (const i of [1]) {\n\t\tx += i;\n\t}\n};' }, 'an async arrow function'],
	['module', { module: 'export async function f() {\n\tfor await (const i of [1]) console.debug(i);\n}' }, 'an async function of the module script'],
	['template', { template: '<button on:click={async () => {\n\tfor await (const i of [1]) x += i;\n}}>a</button>' }, 'a function of the template']
]))
	add({ ...p, name: `for-await-${name}`, spec: ['mode.for-await'], description: `A for await statement in ${what}` });
add({ name: 'for-await-module-script', module: 'for await (const i of [1]) console.debug(i);', options: ASYNC, spec: ['mode.for-await'], description: 'A for await statement at the top level of the module script' });
add({ name: 'for-await-with-await', instance: 'for await (const i of await [1]) x += i;', options: ASYNC, spec: ['mode.await-instance'], description: 'An await expression in the head of a for await statement of the instance script' });

// ---- mode.rune-reference -----------------------------------------------------------------------
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['state', { instance: 'let s = $state(0);' }, '$state in the instance script'],
	['state-raw', { instance: 'let s = $state.raw(0);' }, '$state.raw in the instance script'],
	['derived', { instance: 'let s = $derived(1);' }, '$derived in the instance script'],
	['derived-by', { instance: 'let s = $derived.by(() => 1);' }, '$derived.by in the instance script'],
	['effect', { instance: '$effect(() => {});' }, '$effect in the instance script'],
	['props', { instance: 'let { p } = $props();' }, '$props in the instance script'],
	['inspect', { instance: '$inspect(1);' }, '$inspect in the instance script'],
	['function', { instance: 'function f() {\n\treturn () => $effect.tracking();\n}' }, 'a rune in a function in a function'],
	['class', { instance: 'class A {\n\ta = $state(0);\n}' }, 'a rune in a class field'],
	['block', { instance: 'if (x) {\n\tconst id = $state.snapshot(x);\n}' }, 'a rune in a block'],
	['module', { module: 'let s = $state(0);' }, 'a rune in the module script'],
	['module-function', { module: 'export function f() {\n\t$effect(() => {});\n}' }, 'a rune in a function of the module script'],
	['template', { template: '{$state.snapshot(x)}' }, 'a rune in an expression tag'],
	['template-attribute', { template: '<p title="a{$state.snapshot(x)}"></p>' }, 'a rune in an attribute'],
	['template-function', { template: '<button onclick={() => $effect.tracking()}>a</button>' }, 'a rune in an event attribute'],
	['template-each', { template: '{#each [1] as i}{$state.snapshot(i)}{/each}' }, 'a rune in an each block'],
	['other-scope', { instance: 'function f($state) {\n\treturn $state;\n}\nlet s = $state(0);' }, 'a rune outside a function with a parameter of the same name'],
	['member', { instance: 'const o = { [$state.snapshot(1)]: 1 };' }, 'a rune in a computed key'],
	['typeof', { template: '{$effect.tracking() ? 1 : 2}' }, 'a rune in a condition'],
	['catch', { instance: 'function f() {\n\ttry {\n\t} catch ($state) {}\n\treturn $state.snapshot(1);\n}' }, 'a rune after a catch clause with a parameter of the same name'],
	['inner-block', { instance: 'function f() {\n\treturn [($state) => $state, $state.snapshot(1)];\n}' }, 'a rune next to a function with a parameter of the same name'],
	['snippet-default', { template: '{#snippet s(a = $state.snapshot(1))}{a}{/snippet}' }, 'a rune in the default value of a snippet parameter'],
	['parameter-default', { instance: 'function f($effect, a = $state.snapshot(1)) {}' }, 'a rune in a default value next to a parameter with another name']
]))
	add({ ...p, name: `rune-${name}`, spec: ['mode.rune-reference'], description: `A free reference to a rune name: ${what}` });
add({ name: 'rune-bindable', instance: 'let b = $bindable(0);', label: false, spec: ['mode.rune-reference'], description: 'A free reference to a rune name: $bindable in an initializer' });
add({ name: 'rune-host', instance: 'const h = $host();', label: false, spec: ['mode.rune-reference'], description: 'A free reference to a rune name: $host in a component that is no custom element' });

// ---- mode.shadowed -----------------------------------------------------------------------------
for (const r of RUNES) {
	add({ name: `shadowed-${r}-function`, instance: `function f($${r}) {\n\treturn $${r}(0);\n}`, spec: ['mode.shadowed'], description: `A reference to a parameter named $${r}` });
	add({ name: `shadowed-${r}-template`, template: `{[1].map(($${r}) => $${r} + 1)}`, spec: ['mode.shadowed'], description: `A reference to a parameter named $${r} in the template` });
}
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['nested', { instance: 'function f($state) {\n\treturn () => [$state].map((a) => $state(a));\n}' }, 'a parameter, in functions inside the function'],
	['pattern', { instance: 'const f = ({ $state, a: [$derived], ...$props }) => $state + $derived + $props;' }, 'parameters in a pattern'],
	['method', { instance: 'const o = {\n\tm($state) {\n\t\treturn typeof $state;\n\t}\n};' }, 'a parameter of a method'],
	['module', { module: 'export function f($state) {\n\treturn $state.raw(0);\n}' }, 'a parameter of a function of the module script'],
	['handler', { template: '<button on:click={($effect) => {\n\t$effect.preventDefault();\n}}>a</button>' }, 'a parameter of an event handler'],
	['variable', { instance: 'function f() {\n\tconst $state = 1;\n\treturn $state;\n}' }, 'a variable of the function'],
	['hoisted', { instance: 'function f() {\n\tif (x) {\n\t\tvar $state = 1;\n\t}\n\treturn $state;\n}' }, 'a variable of a block of the function'],
	['catch', { instance: 'function f() {\n\ttry {\n\t} catch ($state) {\n\t\treturn $state;\n\t}\n}' }, 'a parameter of a catch clause'],
	['class', { instance: 'function f() {\n\tclass $state {}\n\treturn new $state();\n}' }, 'a class of the function'],
	['each', { template: '{#each [1] as $effect}{$effect}{/each}' }, 'the context of an each block'],
	['each-index', { template: '{#each [1] as i, $state}{i}{$state}{/each}' }, 'the index of an each block'],
	['then', { template: '{#await 1 then $state}{$state}{/await}' }, 'the value of an await block'],
	['snippet', { template: '{#snippet s($state)}{$state}{/snippet}' }, 'a parameter of a snippet'],
	['const', { template: '{#if x}{@const $state = 1}{$state}{/if}' }, 'a {@const} tag'],
	['default', { instance: 'function f($state, a = $state) {\n\treturn a;\n}' }, 'a parameter, in the default value of the next one']
]))
	add({ ...p, name: `shadowed-${name}`, spec: ['mode.shadowed'], description: `A reference to a declared name that is a rune name: ${what}` });

// ---- mode.store-candidate ----------------------------------------------------------------------
for (const r of RUNES) {
	add({ name: `store-${r}-import`, instance: `import { ${r} } from './stores.js';`, template: `{$${r}}`, spec: ['mode.store-candidate'], description: `A reference to $${r} in the template and an import named ${r}` });
	add({ name: `store-${r}-const`, instance: `import { writable } from 'svelte/store';\nconst ${r} = writable(0);\nconst v = $${r};`, spec: ['mode.store-candidate'], description: `A reference to $${r} in the instance script and a variable named ${r}` });
}
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['module', { module: "import { writable } from 'svelte/store';\nexport const state = writable(0);", template: '{$state}' }, 'a variable of the module script'],
	['no-initializer', { instance: 'export let state;', template: '{$state}' }, 'an exported variable without an initializer'],
	['pattern', { instance: "import * as stores from './stores.js';\nconst { state } = stores;", template: '{$state}' }, 'a variable of a pattern'],
	['call', { instance: "import { state } from './stores.js';\nconst f = () => $state(0);" }, 'a call of the store value'],
	['function', { instance: 'function state() {}\nconst f = () => $state;' }, 'a function'],
	['class', { instance: 'class state {}\nconst f = () => $state;' }, 'a class'],
	['implicit', { instance: '$: state = x;', template: '{$state}' }, 'an implicit declaration of a reactive statement'],
	['nested-var', { instance: 'if (x === 0) {\n\tvar state;\n}', template: '{$state}' }, 'a var declaration in a block'],
	['nested-var-for', { instance: 'for (var state of []);\nconst f = () => $state;' }, 'a var declaration in the head of a loop'],
	['nested-var-try', { instance: 'try {\n\tvar { state } = {};\n} catch {}', template: '{$state}' }, 'a var declaration with a pattern in a try statement'],
	['nested-var-module', { module: 'if (1) {\n\tvar state;\n}', template: '{$state}' }, 'a var declaration in a block of the module script']
]))
	add({ ...p, name: `store-${name}`, spec: ['mode.store-candidate'], description: `A reference to $state and ${what} named state` });
add({ name: 'store-rune-initializer', instance: 'let state = $state(0);', spec: ['mode.rune-reference'], description: 'A variable named state that a call of $state initializes' });
add({ name: 'store-other-rune-initializer', instance: 'let effect = $state(0);\n$effect(() => {});', spec: ['mode.rune-reference'], description: 'A reference to $effect and a variable named effect that a call of $state initializes' });
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['block-let', { instance: 'if (x) {\n\tlet state = 1;\n}\nlet d = $state(0);' }, 'a let declaration in a block'],
	['function-var', { instance: 'function f() {\n\tvar state = 1;\n}\nlet d = $state(0);' }, 'a var declaration in a function'],
	['type-import', { ts: true, instance: "import type { state } from './stores.js';\nlet d = $state(0);" }, 'a type-only import'],
	['type-specifier', { ts: true, instance: "import { type state, count } from './stores.js';\nlet d = $state(0);" }, 'a type-only import specifier'],
	['declare', { ts: true, instance: 'declare const state: any;\nlet d = $state(0);' }, 'an ambient declaration'],
	['type', { ts: true, instance: 'type state = number;\nlet d = $state(0);' }, 'a type']
]))
	add({ ...p, name: `store-not-${name}`, spec: ['mode.rune-reference'], description: `A reference to $state and ${what} named state, which declares nothing at the top level` });
add({ name: 'store-and-rune', instance: "import { state } from './stores.js';\nlet d = $derived($state);", spec: ['mode.rune-reference'], description: 'A store named state and a free reference to $derived' });

// ---- mode.derived-store-import -----------------------------------------------------------------
for (const [name, p, what, id] of /** @type {Array<[string, Part, string, string?]>} */ ([
	['instance', { instance: "import { derived } from 'svelte/store';\nlet d = $derived(1);" }, 'derived imported from svelte/store'],
	['module', { module: "import { derived } from 'svelte/store';\nexport const store = derived([], () => 1);", instance: 'let d = $derived(1);' }, 'derived imported from svelte/store in the module script'],
	['alias', { instance: "import { readable as derived } from 'svelte/store';\nlet d = $derived.by(() => 1);" }, 'readable imported as derived from svelte/store'],
	['other-module', { instance: "import { derived } from './stores.js';", template: '{$derived}' }, 'derived imported from another module', 'mode.store-candidate'],
	['other-name', { instance: "import { derived as state } from 'svelte/store';\nconst f = () => $state;" }, 'derived imported as state from svelte/store', 'mode.store-candidate'],
	['unused', { instance: "import { derived } from 'svelte/store';\nconst store = derived([], () => 1);", template: '{$store}' }, 'derived imported from svelte/store without a reference to $derived', 'mode.default-legacy']
]))
	add({ ...p, name: `derived-${name}`, spec: [id ?? 'mode.derived-store-import'], description: `A component with ${what}` });

// ---- mode.other-dollar-names -------------------------------------------------------------------
for (const n of ['count', 'Foo', 'State', 'states', 'stat', 'effects', 'prop', 'state_', '_'])
	add({ name: `other-${n === 'State' ? 'upper-state' : n}`, instance: `import { count as ${n} } from './stores.js';\nconst f = () => $${n};`, template: `{$${n}}`, spec: ['mode.other-dollar-names'], description: `References to $${n}` });
add({ name: 'other-props', template: '{$$props.a}{$$restProps.b}{$$slots.c}', spec: ['mode.other-dollar-names'], description: 'References to $$props, $$restProps and $$slots' });

// ---- the model ---------------------------------------------------------------------------------
/** @type {Array<{ c: Case, file: string, text: string, filename: string, co: any, ast?: any, out?: any }>} */
const rows = cases.flatMap((c) =>
	[['main.svelte', source(c)], ...(c.child ? [['Child.svelte', source(c.child)]] : [])].map(([file, text]) => ({ c, file, text, filename: `/${file}`, co: c.options ?? {} }))
);

/** The `runes` field of the input of `check-mode`. @param {Case} c @param {string} filename */
function runesInput(c, filename) {
	if (typeof c.runes !== 'string') return c.runes ?? null;
	const f = (0, eval)(`(${c.runes})`);
	try {
		return { answers: [{ filename, returns: f({ filename }) ?? null }] };
	} catch (e) {
		return { answers: [{ filename, throws: String(/** @type {any} */ (e).message) }] };
	}
}

{
	const outs = await runMode(rows.map((r) => ({ name: r.c.name, text: r.text, co: r.co, filename: r.filename, runes: runesInput(r.c, r.filename) })));
	rows.forEach((r, k) => (r.out = outs[k]));
}

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');
/** @type {string[]} */
const failures = [];
for (const c of cases) {
	const own = rows.filter((r) => r.c === c);
	/** @type {Set<string>} */
	const errors = new Set();
	for (const { file, out, filename } of own) {
		if (out.error || out.throws) failures.push(`${c.name}/${file}: ${out.error ?? out.throws}`);
		else {
			if (!out.ready) failures.push(`${c.name}/${file}: Ready does not hold`);
			if (!out.initsOk) failures.push(`${c.name}/${file}: an initializer has no entry in the syntax table`);
			if (!out.moduleApart) failures.push(`${c.name}/${file}: ModuleApart does not hold`);
			const called = typeof c.runes === 'string' && !/runes/.test(c.element ?? '');
			if (JSON.stringify(out.calls) !== JSON.stringify(called ? [{ filename }] : [])) failures.push(`${c.name}/${file}: calls ${JSON.stringify(out.calls)}`);
			for (const d of out.diagnostics) if (d.severity === 'error') errors.add(d.code);
		}
	}
	// the specification does not order early errors
	if (errors.size > 1) failures.push(`${c.name}: several codes: ${[...errors]} (${own.map((r) => r.out.mode)})`);
	const [code] = errors;
	if (c.child && code) throw new Error(`${c.name}: ${code}`);
	const outcome = `${own.map((r) => r.out.mode).join(' ')}: ${code ?? 'compile'}`;
	stats[outcome] = (stats[outcome] ?? 0) + 1;
	const fields = [
		...(c.runes === undefined ? [] : [`runes: ${c.runes}`]),
		...Object.entries(c.options ?? {}).map(([k, v]) => `${k}: ${JSON.stringify(v).replace(/"(\w+)":/g, '$1: ').replace(/([{}])/g, (m) => (m === '{' ? '{ ' : ' }'))}`)
	];
	const options = fields.length ? `\tcompileOptions: {\n\t\t${fields.join(',\n\t\t')}\n\t}` : '';
	const parts = [`\tspec: ${JSON.stringify(c.spec)}`, `\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)}`, `\tkind: '${code ? 'compile-error' : c.child ? 'ssr' : 'compile'}'`, ...(options ? [options] : []), ...(code ? [`\terror: { code: '${code}' }`] : c.child ? [`\thtml: '<p>text</p>'`] : [])];
	for (const r of own) files.set(`${c.name}/${r.file}`, r.text);
	if (own.some((r) => r.text.includes('./stores.js'))) files.set(`${c.name}/stores.js`, STORES);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/01-source-text-01.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic, Annex D, \`check-mode\`; ${own.map((r) => `${r.file}: ${r.out.mode}`).join(', ')}). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n${parts.join(',\n')}\n});\n`
	);
}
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
	console.log(`${NAME}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: cases.length, ...stats }, null, 1));
}
