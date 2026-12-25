#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-01-source-text-02) for the early errors of
 * the mode (sec-mode-determination), for declaration tags in legacy components
 * (mode.unmarked.declaration-tag) and for top-level `await` (sec-script-top-level-await-early-errors) from two commands
 * of the Lean models:
 *
 * - `svelte-model check-mode-errors` (formal/lean/SvelteStatic/Pkg01SourceText02*.lean) gives the
 *   diagnostics of a component. The script also reads the hypotheses of the theorems (`Ready`,
 *   `ForReady`, `LabelsAgree`, `Apart`, `OperandsApart`), their right-hand sides, and whether the
 *   diagnostics stay the same when the labels other than `$` are removed, when the nested labels are
 *   renamed, and when the accepted `await`s of a script are removed. It fails if a hypothesis or a
 *   theorem is false for a generated component;
 * - `svelte-model script-labels` (formal/lean/SvelteReactivity/Pkg01SourceText02Labels*.lean) runs an
 *   instance script with labelled statements and the changes of its state.
 *
 * - props-*, rest-props-*: free references to `$$props` and `$$restProps`, in both modes;
 * - reactive-*, label-*, nested-*: the label `$` and other labels, at the top level and below it;
 * - tag-*: a declaration tag in an unmarked component and with each mark;
 * - instance-*, module-*, for-await-*: `await` and `for await` in every place, with and without
 *   `experimental.async` and in both modes;
 * - run-*: the output of scripts with labelled statements, when they are evaluated and after state
 *   that they read changes; `run-legacy-*` are the contrast, the label `$` in legacy mode; run-random-*
 *   are programs of a fixed pseudo-random sequence.
 *
 * Not generated, because the reference deviates (sec-annex-f-for-await): a component whose only
 * top-level await is a `for await` statement of the instance script, with a runes option or element
 * other than the accepted combination.
 *
 *   node tools/lean-packages/01-source-text-02.js [--check]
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
import { extInput } from '../lean-check/es.js';
import { sideTable, declarations } from '../lean-check/unified.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-01-source-text-02';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

const ASYNC = { experimental: { async: true } };

/**
 * @typedef {{ module?: string, instance?: string, template?: string, element?: string }} Part
 * @typedef {Part & { name: string, options?: any, spec: string[], description: string }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {Case} c */
const add = (c) => cases.push(c);
const RUNES = { runes: true };
const LEGACY = { runes: false };

/** @param {Part} p */
function source(p) {
	const script = (/** @type {string} */ attrs, /** @type {string} */ s) => `<script${attrs}>\n${s.replace(/^(?=.)/gm, '\t')}\n</script>\n\n`;
	return (p.element ? `${p.element}\n\n` : '') + (p.module ? script(' module', p.module) : '') + (p.instance ? script('', p.instance) : '') + `${p.template ?? '<p>text</p>'}\n`;
}

// ---- mode.runes.props-invalid, mode.runes.rest-props-invalid -----------------------------------
for (const [name, id] of [
	['$$props', 'mode.runes.props-invalid'],
	['$$restProps', 'mode.runes.rest-props-invalid']
]) {
	const short = name === '$$props' ? 'props' : 'rest-props';
	for (const [place, p, what] of /** @type {Array<[string, Part, string]>} */ ([
		['instance', { instance: `const a = ${name};` }, 'in the instance script'],
		['member', { instance: `const a = ${name}.a;` }, 'as the object of a member expression'],
		['function', { instance: `function f() {\n\treturn () => ${name}.a;\n}` }, 'in a function in a function'],
		['class', { instance: `class A {\n\ta = ${name}.a;\n}` }, 'in a class field'],
		['shorthand', { instance: `const a = { ${name} };` }, 'as a shorthand property'],
		['tag', { template: `{${name}.a}` }, 'in an expression tag'],
		['attribute', { template: `<p title="a{${name}.a}"></p>` }, 'in an attribute'],
		['spread', { template: `<p {...${name}}></p>` }, 'in a spread attribute'],
		['handler', { template: `<button onclick={() => ${name}.a}>a</button>` }, 'in an event attribute'],
		['if', { template: `{#if ${name}.a}a{/if}` }, 'in an if block'],
		['snippet', { template: `{#snippet s(a)}{${name}.a}{/snippet}\n{@render s(1)}` }, 'in a snippet'],
		['const', { template: `{#if true}{@const a = ${name}.a}{a}{/if}` }, 'in a const tag'],
		['module', { module: `const a = ${name};` }, 'in the module script'],
		['target', { instance: `${name} = 1;` }, 'as the target of an assignment'],
		['class-name', { instance: `const A = class ${name} {};` }, 'as the name of a class expression'],
		['directive', { template: `<p use:${name}.a></p>` }, 'as the name of a directive']
	]))
		for (const options of place === 'instance' || place === 'tag' ? [RUNES, LEGACY, {}] : [RUNES])
			add({ ...p, name: `${short}-${place}${options === RUNES ? '' : options === LEGACY ? '-legacy' : '-default'}`, options, spec: [id], description: `${options === RUNES ? 'Runes mode' : options === LEGACY ? 'Legacy mode' : 'No runes option'} and a reference to ${name} ${what}` });
	for (const [place, p, what] of /** @type {Array<[string, Part, string]>} */ ([
		['parameter', { instance: `function f(${name}) {\n\treturn ${name}.a;\n}` }, 'to a parameter with this name'],
		['template-parameter', { template: `{((${name}) => ${name})(1)}` }, 'to a parameter with this name in the template'],
		['string', { instance: `const a = '${name}';`, template: `<p title="${name}">${name}</p>` }, 'only in strings and text'],
		['property', { instance: `const a = { ${name}: 1 };`, template: `{a.${name}}` }, 'only as a property name']
	]))
		add({ ...p, name: `${short}-not-free-${place}`, options: RUNES, spec: [id], description: `Runes mode and ${name}, ${what}` });
	add({ name: `${short}-rune`, instance: 'let a = $state(0);', template: `{${name}.a}{a}`, spec: [id], description: `A component that a rune puts in runes mode and a reference to ${name}` });
	add({ name: `${short}-element`, element: '<svelte:options runes />', template: `{${name}.a}`, spec: [id], description: `A component that svelte:options puts in runes mode and a reference to ${name}` });
	add({ name: `${short}-snippet-parameter`, options: RUNES, template: `{#snippet s(a, b = ${name}.a)}{a}{b}{/snippet}\n{@render s(1)}`, spec: [id], description: `Runes mode and a reference to ${name} in the default value of a snippet parameter` });
}

// ---- mode.runes.reactive-statement -------------------------------------------------------------
for (const [name, statement, what] of [
	['assignment', '$: y = x;', 'an assignment'],
	['block', '$: {\n\ty = x;\n}', 'a block'],
	['if', '$: if (x) y = 1;', 'an if statement'],
	['call', '$: console.debug(x);', 'a call'],
	['empty', '$: ;', 'an empty statement'],
	['label', '$: a: y = x;', 'another labelled statement'],
	['break', '$: {\n\tif (x) break $;\n\ty = x;\n}', 'a block with a break to the label']
])
	for (const options of [RUNES, LEGACY, {}])
		add({ name: `reactive-${name}${options === RUNES ? '' : options === LEGACY ? '-legacy' : '-default'}`, options, instance: `let x = 0, y = 0;\n${statement}`, spec: ['mode.runes.reactive-statement'], description: `${options === RUNES ? 'Runes mode' : options === LEGACY ? 'Legacy mode' : 'No runes option'} and a top-level statement with the label $: ${what}` });
add({ name: 'reactive-rune', instance: 'let x = $state(0), y;\n$: y = x;', spec: ['mode.runes.reactive-statement'], description: 'A component that a rune puts in runes mode and a top-level statement with the label $' });
add({ name: 'reactive-after', instance: 'let x = $state(0);\nlet y = 0;\nfunction f() {}\na: y = 1;\n$: y = x;', spec: ['mode.runes.reactive-statement'], description: 'The label $ on the last statement of the instance script' });

// ---- mode.runes.other-labels -------------------------------------------------------------------
for (const [name, statement] of [
	['block', 'label: {\n\tif (x) break label;\n\ty = x;\n}'],
	['for', 'outer: for (const i of [1, 2]) {\n\tfor (const j of [1, 2]) {\n\t\tif (i === j) continue outer;\n\t\ty = j;\n\t}\n}'],
	['while', 'loop: while (true) break loop;'],
	['expression', 'label: y = x;'],
	['two-dollars', '$$: y = x;'],
	['dollar-name', '$a: y = x;'],
	['underscore', '_: y = x;'],
	['rune-name', '$state: y = 1;'],
	['two-labels', 'a: b: y = x;'],
	['dollar-inside', 'a: $: y = x;']
])
	for (const options of [RUNES, LEGACY])
		add({ name: `label-${name}${options === RUNES ? '' : '-legacy'}`, options, instance: `let x = 0, y = 0;\n${statement}`, spec: name === 'dollar-inside' ? ['mode.runes.other-labels', 'mode.runes.nested-dollar-label'] : ['mode.runes.other-labels'], description: `${options === RUNES ? 'Runes' : 'Legacy'} mode and the top-level statement ${statement.split('\n')[0]}` });

// ---- mode.runes.nested-dollar-label ------------------------------------------------------------
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['block', { instance: 'let x = 0, y;\n{\n\t$: y = x;\n}' }, 'in a block'],
	['if', { instance: 'let x = 0, y;\nif (x) $: y = x;' }, 'in an if statement'],
	['for', { instance: 'let y;\nfor (const i of [1]) {\n\t$: y = i;\n}' }, 'in a loop'],
	['try', { instance: 'let x = 0, y;\ntry {\n\t$: y = x;\n} catch {}' }, 'in a try statement'],
	['switch', { instance: 'let x = 0, y;\nswitch (x) {\n\tcase 0:\n\t\t$: y = x;\n}' }, 'in a switch statement'],
	['function', { instance: 'let x = 0, y;\nfunction f() {\n\t$: y = x;\n}' }, 'in a function'],
	['arrow', { instance: 'let x = 0, y;\nconst f = () => {\n\t$: for (;;) break $;\n};' }, 'in an arrow function'],
	['method', { instance: 'let x = 0, y;\nclass A {\n\tm() {\n\t\t$: y = x;\n\t}\n}' }, 'in a method'],
	['handler', { instance: 'let x = 0, y;', template: '<button onclick={() => {\n\t$: y = x;\n}}>a</button>' }, 'in a function of the template'],
	['static-block', { instance: 'let x = 0, y;\nclass A {\n\tstatic {\n\t\t$: y = x;\n\t}\n}' }, 'in a class static block'],
	['module-function', { module: 'export function f() {\n\tlet y;\n\t$: y = 1;\n}' }, 'in a function of the module script']
]))
	for (const options of [RUNES, LEGACY])
		add({ ...p, name: `nested-${name}${options === RUNES ? '' : '-legacy'}`, options, spec: ['mode.runes.nested-dollar-label'], description: `${options === RUNES ? 'Runes' : 'Legacy'} mode and a statement with the label $ ${what}` });

add({ name: 'nested-module-top', module: 'let y;\n$: y = 1;', options: RUNES, spec: ['mode.runes.nested-dollar-label'], description: 'Runes mode and a statement with the label $ at the top level of the module script' });

// ---- mode.unmarked.declaration-tag -------------------------------------------------------------
const TAG = '{const a = 1}\n<p>{a}</p>';
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['unmarked', {}, 'no script'],
	['unmarked-let', { template: '{let a = 1}\n<button onclick={() => (a += 1)}>{a}</button>' }, 'no script, declared with let'],
	['unmarked-nested', { template: `{#if true}\n\t{const a = 1}\n\t<p>{a}</p>\n{/if}` }, 'no script, in an if block'],
	['unmarked-script', { instance: 'let x = 0;' }, 'a variable of the instance script'],
	['unmarked-export-const', { instance: 'export const x = 0;' }, 'an exported const'],
	['unmarked-export-function', { instance: 'export function f() {}' }, 'an exported function'],
	['unmarked-export-const-specifier', { instance: 'const x = 0;\nexport { x };' }, 'an export specifier of a const'],
	['unmarked-export-var', { instance: 'export var x = 0;\nconsole.debug(x);' }, 'an exported var'],
	['unmarked-export-import', { instance: "import x from './x.js';\nexport { x };" }, 'an export specifier of an import'],
	['unmarked-nested-label', { instance: 'let y;\n{\n\t$: y = 1;\n}' }, 'a nested label'],
	['unmarked-module-label', { module: 'let y;\na: y = 1;' }, 'a label in the module script'],
	['unmarked-module-const', { module: 'export const x = 0;' }, 'an exported const of the module script'],
	['unmarked-parameter', { instance: 'function f($$props) {\n\treturn $$props;\n}' }, 'a parameter named $$props'],
	['unmarked-slots', { instance: 'const s = $$slots;' }, 'a reference to $$slots'],
	['runes', { instance: 'let x = $state(0);' }, 'a rune'],
	['marked-reactive', { instance: 'let y;\n$: y = 1;' }, 'a reactive statement'],
	['marked-label', { instance: 'let y;\na: y = 1;' }, 'a top-level label'],
	['marked-props', { template: `${TAG}\n{$$props.a}` }, 'a reference to $$props'],
	['marked-module-props', { module: 'const f = () => $$props;' }, 'a reference to $$props in the module script'],
	['marked-rest-props', { instance: 'const f = () => $$restProps;' }, 'a reference to $$restProps in a function'],
	['marked-export-let', { instance: 'export let x = 0;' }, 'an exported let'],
	['marked-export-let-pattern', { instance: 'export let { x } = { x: 1 };' }, 'an exported let with a pattern'],
	['marked-specifier', { instance: 'let x = 0;\nexport { x };' }, 'an export specifier of a let'],
	['marked-specifier-alias', { instance: 'let x = 0;\nexport { x as y };' }, 'an export specifier with an alias'],
	['marked-module-let', { module: 'export let x = 0;' }, 'an exported let of the module script'],
	['marked-module-specifier', { module: 'let x = 0;\nexport { x };' }, 'an export specifier of a let of the module script'],
	['marked-nested', { instance: 'export let x = 0;', template: `{#each [1] as i}\n\t{const a = i}\n\t<p>{a}{x}</p>\n{/each}` }, 'an exported let, in an each block']
]))
	add({ template: TAG, ...p, name: `tag-${name}`, spec: ['mode.unmarked.declaration-tag'], description: `A declaration tag in a component without a runes option, with ${what}` });
add({ name: 'tag-option-false', template: TAG, options: LEGACY, spec: ['mode.unmarked.declaration-tag'], description: 'A declaration tag and the compile option runes: false' });
add({ name: 'tag-option-true', template: TAG, options: RUNES, spec: ['mode.unmarked.declaration-tag'], description: 'A declaration tag and the compile option runes: true' });
add({ name: 'tag-element-false', template: TAG, element: '<svelte:options runes={false} />', spec: ['mode.unmarked.declaration-tag'], description: 'A declaration tag and <svelte:options runes={false} />' });
add({ name: 'tag-element-true', template: TAG, element: '<svelte:options runes />', spec: ['mode.unmarked.declaration-tag'], description: 'A declaration tag and <svelte:options runes />' });
add({ name: 'marked-without-tag', instance: 'export let x = 0;\n$: console.debug(x);', template: '{x}{$$props.a}', spec: ['mode.unmarked.declaration-tag'], description: 'A marked component without a declaration tag' });

// ---- source.tla.instance-experimental, instance-legacy, instance-allowed -----------------------
for (const [name, instance, what] of [
	['statement', 'await 1;', 'as a statement'],
	['initializer', 'const a = await 1;', 'in an initializer'],
	['block', '{\n\tawait 1;\n}', 'in a block'],
	['if', 'let x = 0;\nif (x) x = await 1;', 'in an if statement'],
	['loop', 'let x = 0;\nfor (const i of await [1]) x += i;', 'in the head of a loop'],
	['try', 'try {\n\tawait 1;\n} catch {}', 'in a try statement'],
	['argument', 'console.debug([{ a: `${await 1}` }]);', 'in a template literal in an argument'],
	['label', 'let x;\na: x = await 1;', 'in a labelled statement'],
	['class', 'class A {\n\t[await 1] = 1;\n}', 'in a computed key of a class']
])
	for (const [mode, options, id] of /** @type {Array<[string, any, string]>} */ ([
		['sync', {}, 'source.tla.instance-experimental'],
		['sync-runes', RUNES, 'source.tla.instance-experimental'],
		['sync-false', { ...RUNES, experimental: { async: false } }, 'source.tla.instance-experimental'],
		['async', ASYNC, 'source.tla.instance-allowed'],
		['async-runes', { ...RUNES, ...ASYNC }, 'source.tla.instance-allowed'],
		['async-legacy', { ...LEGACY, ...ASYNC }, 'source.tla.instance-legacy']
	]))
		if (name === 'statement' || name === 'block' || !/false|sync-runes$/.test(mode)) add({ name: `instance-${name}-${mode}`, instance, options, spec: [id], description: `await at the top level of the instance script, ${what} (${JSON.stringify(options).replace(/"/g, '')})` });
add({ name: 'instance-element-legacy', element: '<svelte:options runes={false} />', instance: 'await 1;', options: ASYNC, spec: ['source.tla.instance-legacy'], description: 'await at the top level of the instance script and <svelte:options runes={false} />' });
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['function', { instance: 'async function f() {\n\tawait 1;\n}' }, 'in an async function'],
	['arrow', { instance: 'const f = async () => await 1;' }, 'in an async arrow function'],
	['method', { instance: 'class A {\n\tasync m() {\n\t\tawait 1;\n\t}\n}' }, 'in a method']
]))
	for (const options of [{}, { ...LEGACY, ...ASYNC }])
		add({ ...p, name: `instance-in-${name}${options === ASYNC || 'runes' in options ? '-legacy' : ''}`, options, spec: ['source.tla.instance-experimental', 'source.tla.instance-legacy'], description: `await ${what} of the instance script (${JSON.stringify(options).replace(/"/g, '')})` });

// ---- source.tla.module-script ------------------------------------------------------------------
for (const [name, module] of [
	['statement', 'await 1;'],
	['export', 'export const a = await 1;'],
	['block', 'if (1) {\n\tawait 1;\n}'],
	['function', 'const f = async () => {\n\tawait 1;\n};'],
	['for-await', 'for await (const i of [1]) console.debug(i);']
])
	for (const [mode, options] of /** @type {Array<[string, any]>} */ ([
		['default', {}],
		['runes', RUNES],
		['legacy', LEGACY],
		['async', ASYNC],
		['async-legacy', { ...LEGACY, ...ASYNC }]
	]))
		add({ name: `module-${name}-${mode}`, module, options, spec: name === 'for-await' ? ['source.tla.module-script', 'source.tla.for-await'] : ['source.tla.module-script'], description: `The module script ${module.split('\n')[0]} (${JSON.stringify(options).replace(/"/g, '')})` });
add({ name: 'module-state', module: 'let a = $state(await 1);', spec: ['source.tla.module-script'], description: 'await in the argument of $state in the module script' });
add({ name: 'module-with-binding', module: 'await 1;\nconst f = async () => await 1;', instance: 'let v = $state(1);', template: '<input bind:value={() => v, (x) => (v = x)} />', spec: ['source.tla.module-script'], description: 'await in the module script of a component with a function binding' });
add({ name: 'module-legacy-reactive', module: 'const a = await 1;', instance: 'let y;\n$: y = a;', options: ASYNC, spec: ['source.tla.module-script'], description: 'await in the module script does not select runes mode: a reactive statement is accepted' });

// ---- source.tla.for-await ----------------------------------------------------------------------
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['function', { instance: 'let x = 0;\nasync function f() {\n\tfor await (const i of [1]) x += i;\n}' }, 'an async function'],
	['arrow', { instance: 'let x = 0;\nconst f = async () => {\n\tfor await (const i of [1]) x += i;\n};' }, 'an async arrow function'],
	['handler', { instance: 'let x = 0;', template: '<button onclick={async () => {\n\tfor await (const i of [1]) x += i;\n}}>a</button>' }, 'a function of the template']
]))
	for (const options of [{}, RUNES, LEGACY, { ...LEGACY, ...ASYNC }])
		add({ ...p, name: `for-await-${name}${'runes' in options ? `-${options.runes}` : ''}${'experimental' in options ? '-async' : ''}`, options, spec: ['source.tla.for-await'], description: `A for await statement in ${what} (${JSON.stringify(options).replace(/"/g, '')})` });
for (const [name, instance] of [
	['statement', 'let x = 0;\nfor await (const i of [1]) x += i;'],
	['block', 'let x = 0;\nif (!x) {\n\tfor await (const i of [1]) x += i;\n}']
])
	add({ name: `for-await-${name}-runes-async`, instance, options: { ...RUNES, ...ASYNC }, spec: ['source.tla.for-await', 'source.tla.instance-allowed'], description: `A for await statement at the top level of the instance script (${name}), in runes mode with experimental.async` });
add({ name: 'for-await-with-await', instance: 'let x = 0;\nfor await (const i of await [1]) x += i;', options: { ...LEGACY, ...ASYNC }, spec: ['source.tla.for-await', 'source.tla.instance-legacy'], description: 'A for await statement with an await expression in its head, in legacy mode with experimental.async' });
add({ name: 'for-await-with-await-sync', instance: 'let x = 0;\nfor await (const i of await [1]) x += i;', options: RUNES, spec: ['source.tla.for-await', 'source.tla.instance-experimental'], description: 'A for await statement with an await expression in its head, without experimental.async' });

// ---- the programs of script-labels -------------------------------------------------------------
/**
 * @typedef {number | { v: number } | { add: [E, E] }} E
 * @typedef {{ log: E } | { set: [number, E] } | { if: [E, S, S] } | { block: S[] } | { label: [string, S] } | { break: string }} S
 * @typedef {{ runes: boolean, vals: number[], items: Array<{ label?: string, body: S }>, ops: Array<{ set: [number, number] } | { flush: true }> }} Program
 * @type {Array<{ name: string, spec: string[], description: string, program: Program, out?: any }>}
 */
const programs = [];
const x0 = { v: 0 };
/** @type {S} */
const early = { block: [{ log: x0 }, { if: [x0, { break: 'outer' }, { block: [] }] }, { log: 7 }] };
/** @type {Program['ops']} */
const change = [{ flush: true }, { set: [0, 5] }, { flush: true }, { set: [0, 0] }, { flush: true }];
const OTHER = ['mode.runes.other-labels'];
programs.push(
	{ name: 'run-block', spec: OTHER, description: 'A labelled block that breaks to its label', program: { runes: true, vals: [1], items: [{ label: 'outer', body: early }, { body: { log: { add: [x0, 100] } } }], ops: change } },
	{ name: 'run-block-no-break', spec: OTHER, description: 'A labelled block that does not break', program: { runes: true, vals: [0], items: [{ label: 'outer', body: early }, { body: { log: { add: [x0, 100] } } }], ops: change } },
	{ name: 'run-assignment', spec: OTHER, description: 'A labelled assignment is not a derivation', program: { runes: true, vals: [1, 0], items: [{ label: 'a', body: { set: [1, { add: [x0, 1] }] } }, { body: { log: { v: 1 } } }], ops: change } },
	{ name: 'run-order', spec: OTHER, description: 'Labelled statements run in source order with the other statements', program: { runes: true, vals: [1], items: [{ body: { log: 1 } }, { label: 'a', body: { log: 2 } }, { body: { log: 3 } }, { label: 'b', body: { block: [{ set: [0, 9] }, { log: x0 }] } }, { body: { log: x0 } }], ops: change } },
	{ name: 'run-nested-dollar', spec: ['mode.runes.nested-dollar-label'], description: 'The label $ in a block is an ordinary label', program: { runes: true, vals: [1], items: [{ body: { block: [{ label: ['$', { block: [{ log: x0 }, { if: [x0, { break: '$' }, { block: [] }] }, { log: 7 }] }] }, { log: 8 }] } }], ops: change } },
	{ name: 'run-dollar-in-label', spec: ['mode.runes.nested-dollar-label', ...OTHER], description: 'The label $ in another labelled statement is an ordinary label', program: { runes: true, vals: [2], items: [{ label: 'a', body: { label: ['$', { log: x0 }] } }], ops: change } },
	{ name: 'run-legacy-other', spec: ['legacy.reactive.dependencies'], description: 'In legacy mode, a label other than $ makes no reactive statement', program: { runes: false, vals: [1], items: [{ label: 'outer', body: early }], ops: change } },
	{ name: 'run-legacy-dollar', spec: ['legacy.reactive.dependencies'], description: 'In legacy mode, the label $ makes a statement that runs again', program: { runes: false, vals: [1], items: [{ label: '$', body: { log: x0 } }], ops: change } }
);
{
	// a linear congruential generator: the same programs on every run
	let seed = 20240501;
	const rnd = (/** @type {number} */ n) => ((seed = (seed * 1103515245 + 12345) % 2147483648), Math.floor((seed / 2147483648) * n));
	/** @returns {E} */
	const expr = () => (rnd(3) === 0 ? rnd(10) : rnd(3) === 0 ? { add: [{ v: rnd(2) }, rnd(10)] } : { v: rnd(2) });
	/** @param {number} depth @param {string[]} labels @returns {S} */
	const stm = (depth, labels) => {
		const k = rnd(depth ? 7 : 3);
		if (k === 0 && labels.length) return { if: [{ v: rnd(2) }, { break: labels[rnd(labels.length)] }, { block: [] }] };
		if (k <= 1) return { log: expr() };
		if (k === 2) return { set: [rnd(2), expr()] };
		if (k === 3) return { if: [expr(), stm(depth - 1, labels), stm(depth - 1, labels)] };
		if (k === 4) {
			const l = depth % 2 ? '$' : `l${depth}`;
			return labels.includes(l) ? { log: expr() } : { label: [l, stm(depth - 1, [...labels, l])] };
		}
		return { block: [stm(depth - 1, labels), stm(depth - 1, labels), stm(depth - 1, labels)] };
	};
	for (let i = 0; i < 16; i++) {
		const items = Array.from({ length: 3 }, (_, k) => {
			if (k === 1) return { body: { block: [stm(2, [])] } }; // a block, since `$:` is not allowed at the top level
			const label = `top${k}`;
			return { label, body: { block: [stm(3, [label]), stm(3, [label]), stm(2, [label])] } };
		});
		programs.push({ name: `run-random-${i}`, spec: [...OTHER, 'mode.runes.nested-dollar-label'], description: `Labelled statements of a pseudo-random script (${i})`, program: { runes: true, vals: [rnd(3), rnd(3)], items, ops: [{ set: [0, 3 + rnd(5)] }, { flush: true }, { set: [1, 3 + rnd(5)] }, { flush: true }] } });
	}
}

/** @param {E} e @returns {string} */
const exprText = (e) => (typeof e === 'number' ? String(e) : 'v' in e ? `x${e.v}` : `${exprText(e.add[0])} + ${exprText(e.add[1])}`);
/** @param {S} s @returns {string} */
function stmText(s) {
	const braces = (/** @type {S[]} */ l) => (l.length ? `{\n${l.map(stmText).join('\n').replace(/^(?=.)/gm, '\t')}\n}` : '{}');
	const body = (/** @type {S} */ t) => braces('block' in t ? t.block : [t]);
	if ('log' in s) return `console.log(${exprText(s.log)});`;
	if ('set' in s) return `x${s.set[0]} = ${exprText(s.set[1])};`;
	if ('if' in s) return `if (${exprText(s.if[0])}) ${body(s.if[1])}${'block' in s.if[2] && !s.if[2].block.length ? '' : ` else ${body(s.if[2])}`}`;
	if ('block' in s) return braces(s.block);
	if ('label' in s) return `${s.label[0]}: ${stmText(s.label[1])}`;
	return `break ${s.break};`;
}

// ---- the models --------------------------------------------------------------------------------
/** @param {string} command @param {any} input */
const model = (command, input) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 29 }));

/** @type {string[]} */
const failures = [];
const names = [...cases, ...programs].map((c) => c.name);
if (new Set(names).size !== names.length) throw new Error(`two cases have the same name: ${names.filter((n, i) => names.indexOf(n) !== i)}`);

const texts = cases.map(source);
const conv = cases.map((c, k) => convert(texts[k], c.options ?? {}));
const asts = await runAst(
	texts.map((text, k) => {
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
const outs = model(
	'check-mode-errors',
	cases.map((c, k) => {
		if (!asts[k].ok) throw new Error(`${c.name}: the model rejects the source text: ${JSON.stringify(asts[k].error)}`);
		const base = { ...withParens(conv[k]), component: asts[k].component };
		return { ...codesInput(base, texts[k], c.options ?? {}, { filename: '/main.svelte', warnings: [] }), es: extInput(base, texts[k]).es, side: sideTable(texts[k]) };
	})
);
for (const p of programs) p.out = model('script-labels', p.program);

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
const count = (/** @type {string} */ k) => (stats[k] = (stats[k] ?? 0) + 1);
/** @param {any} o */
const objectText = (o) => JSON.stringify(o).replace(/"(\w+)":/g, '$1: ').replace(/,/g, ', ').replace(/\{/g, '{ ').replace(/\}/g, ' }');
const header = (/** @type {string} */ from) => `// Generated by tools/lean-packages/01-source-text-02.js from the Lean models\n// (${from}). Do not edit: regenerate.\nimport { defineTest } from '#harness';\n\n`;

cases.forEach((c, k) => {
	const out = outs[k];
	if (out.error) return failures.push(`${c.name}: ${out.error}`);
	for (const h of ['ready', 'forReady', 'labelsAgree', 'moduleApart', 'instanceApart', 'moduleKept', 'instanceKept']) if (!out[h]) failures.push(`${c.name}: the hypothesis ${h} does not hold`);
	if (out.mode === 'runes') for (const h of ['plainKept', 'nestedKept']) if (!out[h]) failures.push(`${c.name}: ${h} does not hold`);
	const errors = new Set(out.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code));
	// the right-hand sides of the theorems
	const f = out.facts;
	const runes = out.mode === 'runes';
	for (const [code, holds] of /** @type {Array<[string, boolean]>} */ ([
		['legacy_props_invalid', runes && f.props],
		['legacy_rest_props_invalid', runes && f.restProps],
		['legacy_reactive_statement_invalid', runes && f.reactive],
		['declaration_tag_no_legacy_mode', !runes && f.marked && f.declarationTag],
		['legacy_await_invalid', !runes && f.async && f.await]
	]))
		if (errors.has(code) !== holds) failures.push(`${c.name}: ${code} is ${errors.has(code) ? '' : 'not '}reported against the theorem`);
	// the specification does not order early errors
	if (errors.size > 1) failures.push(`${c.name}: several codes: ${[...errors]}`);
	const [code] = errors;
	count(code ?? 'compile');
	const options = Object.entries(c.options ?? {}).map(([k, v]) => `${k}: ${objectText(v)}`);
	const parts = [
		`\tspec: ${JSON.stringify(c.spec)}`,
		`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)}`,
		`\tkind: '${code ? 'compile-error' : 'compile'}'`,
		...(options.length ? [`\tcompileOptions: { ${options.join(', ')} }`] : []),
		...(code ? [`\terror: { code: '${code}' }`] : [])
	];
	files.set(`${c.name}/main.svelte`, texts[k]);
	files.set(`${c.name}/test.js`, `${header(`formal/lean/SvelteStatic, \`check-mode-errors\`; ${out.mode} mode`)}export default defineTest({\n${parts.join(',\n')}\n});\n`);
});

for (const { name, spec, description, program, out } of programs) {
	const once = out.ops.every((/** @type {number[]} */ l) => l.length === 0) && JSON.stringify(out.mount) === JSON.stringify(out.ecma);
	if (out.ordinary !== once) failures.push(`${name}: the output is ${JSON.stringify(out)}`);
	const decl = program.vals.map((v, i) => `let x${i} = ${program.runes ? `$state(${v})` : v};`);
	const items = program.items.map(({ label, body }) => (label ? `${label}: ` : '') + stmText(body));
	const sets = program.ops.filter((o) => 'set' in o);
	const buttons = sets.map((o) => `<button onclick={() => (x${o.set[0]} = ${o.set[1]})}>set</button>`);
	const values = (/** @type {string[]} */ l) => l.map((v) => `<p>${v}</p>`).join('\n');
	files.set(`${name}/main.svelte`, `${source({ instance: [...decl, '', ...items].join('\n'), template: '' }).trimEnd()}\n\n${buttons.join('\n')}\n${values(program.vals.map((_, i) => `{x${i}}`))}\n`);
	let k = 0;
	const steps = program.ops.map((o, i) => `\t\t${'set' in o ? `buttons[${k++}].click()` : 'flushSync()'};\n\t\tassert.deepEqual(logs.splice(0), ${JSON.stringify(out.ops[i])});`);
	count('runtime');
	const parts = [
		`\tspec: ${JSON.stringify(spec)}`,
		`\tdescription: ${JSON.stringify(`${description} (generated from the Lean model)`)}`,
		`\tkind: 'runtime'`,
		`\tcompileOptions: { runes: ${program.runes} }`,
		`\ttest({ target, assert, flushSync, logs }) {\n\t\tconst buttons = target.querySelectorAll('button');\n\t\tassert.deepEqual(logs.splice(0), ${JSON.stringify(out.mount)});\n${steps.join('\n')}\n\t\tassert.deepEqual(\n\t\t\t[...target.querySelectorAll('p')].map((p) => p.textContent),\n\t\t\t${JSON.stringify(out.vals.map(String))}\n\t\t);\n\t}`
	];
	files.set(`${name}/test.js`, `${header('formal/lean/SvelteReactivity, `script-labels`')}export default defineTest({\n${parts.join(',\n')}\n});\n`);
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
