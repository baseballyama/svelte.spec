#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-01) for the static rules of `await`
 * (sec-async-enabling) from the Lean model (formal/lean/SvelteStatic/Pkg08Async01*.lean,
 * `svelte-model pkg-08-async-01`), which decides IsSuspendingAwait on the ECMAScript syntax trees:
 *
 * - script-*: a top-level `await` of the instance script in every kind of statement and expression
 *   (async.enable.required-tla);
 * - derived-*: an `await` in the argument of `$derived(...)`, in the scripts, in functions, in the
 *   template and in Svelte modules (async.enable.required-derived);
 * - position-*: every position of async.suspending.positions, and declaration tags
 *   (async.enable.required-template);
 * - illegal-*: `use:`, `transition:`, `in:`, `out:`, `animate:`, attachments and `bind:`
 *   (async.enable.illegal-directive);
 * - function-*: awaits that are not suspending (async.enable.non-suspending);
 * - option-*: values of `experimental.async` (async.enable.option).
 *
 * Each component is compiled without and with the option, with no `runes` option and in legacy mode
 * (async.enable.order, async.enable.runes-only). The expected outcome is what the model reports: the
 * first error of the rules for `await`, whose order is specified, or no error. A component with an
 * error of another rule beside one of these is an error of this script, except for the
 * configurations that a case leaves out (`only`), because the specification does not order them.
 *
 * Not generated: a top-level `for await` statement (a known defect of the reference,
 * sec-annex-f-for-await, tested by 90-formal-static/for-await-*), an `await` in the key of an each
 * block, which the reference accepts without the option, and an `await` in the argument of
 * `$derived(...)` in the body of an arrow-function setter of a function binding, which it accepts
 * with the option (both reported by the package).
 *
 * The syntax trees and the other answers of the JavaScript oracles come from tools/lean-check; the
 * abstract syntax is the one that the model constructs from its own parse (`ast-int`). The script
 * fails if a template expression has no tree, and if the unified check (`check-unified`), which reads
 * the oracle answers instead of the trees, reports other codes for `await`.
 *
 *   node tools/lean-packages/08-async-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput, optValue } from '../lean-check/codes.js';
import { extInput, moduleInput } from '../lean-check/es.js';
import { sideTable, moduleSideTable, declarations } from '../lean-check/unified.js';
import { run } from '../lean-check/unified-run.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-08-async-01';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

const TLA = 'async.enable.required-tla';
const DERIVED = 'async.enable.required-derived';
const TEMPLATE = 'async.enable.required-template';
const ORDER = 'async.enable.order';
const RUNES = 'async.enable.runes-only';
const ILLEGAL = 'async.enable.illegal-directive';
const NONE = 'async.enable.non-suspending';
const OPTION = 'async.enable.option';
const POSITIONS = 'async.suspending.positions';

/** @type {Record<string, any>} */
const CONFIGS = {
	off: {},
	'off-legacy': { runes: false },
	on: { experimental: { async: true } },
	'on-legacy': { experimental: { async: true }, runes: false }
};
/** @type {Record<string, string>} */
const CONFIG_TEXT = {
	off: 'without the option',
	'off-legacy': 'without the option, in legacy mode',
	on: 'with the option',
	'on-legacy': 'with the option, in legacy mode'
};

/**
 * `required`: the requirement that rejects the `await` without the option. `accepted`: the
 * requirements that accept the component with the option in runes mode. `instead`: the code of another
 * rule that rejects the component instead of a rule for `await`.
 * @typedef {{ name: string, source: string, module?: boolean, options: any, what: string, required: string, accepted: string[], instead?: string }} Case
 */
/** @type {Case[]} */
const cases = [];

/**
 * @param {string} name @param {string} source @param {string} what
 * @param {{ required: string, accepted: string[], only?: string[], module?: boolean, instead?: string }} o
 */
function add(name, source, what, { required, accepted, only = Object.keys(CONFIGS), module, instead }) {
	for (const k of only)
		cases.push({ name: `${name}--${k}`, source, module, options: CONFIGS[k], what: `${what}, ${CONFIG_TEXT[k]}`, required, accepted, instead });
}

/** @param {string} body @param {string} [template] */
const script = (body, template = '<p>x</p>') => `<script>\n${body.replace(/^/gm, '\t')}\n</script>\n\n${template}\n`;

// ---- script-* ----------------------------------------------------------------------------------
{
	/** @type {Array<[string, string, string, string[]?]>} */
	const forms = [
		['statement', 'const p = Promise.resolve(1);\nawait p;', 'await as an expression statement'],
		['const', 'const x = await Promise.resolve(1);', 'await in the initializer of a const declaration'],
		['pattern', 'const { x = await Promise.resolve(1) } = {};', 'await in the default value of a pattern'],
		['second', 'const a = 1,\n\tx = await Promise.resolve(a);', 'await in the second declarator'],
		['if', 'if (Math.random() < 2) {\n\tawait Promise.resolve(1);\n}', 'await in an if statement'],
		['nested-blocks', '{\n\twhile (true) {\n\t\tawait Promise.resolve(1);\n\t\tbreak;\n\t}\n}', 'await in a while statement in a block'],
		['for-head', 'for (let i = await Promise.resolve(0); i < 1; i++) {}', 'await in the head of a for statement'],
		['for-of', 'for (const x of await Promise.resolve([1])) {}', 'await in the head of a for-of statement'],
		['try', 'try {\n\tawait Promise.resolve(1);\n} catch {}', 'await in a try statement'],
		['switch', 'switch (await Promise.resolve(1)) {\n\tcase 1:\n}', 'await in the head of a switch statement'],
		['argument', 'const x = Math.max(1, await Promise.resolve(1));', 'await in an argument of a call'],
		['template-literal', 'const x = `a${await Promise.resolve(1)}`;', 'await in a template literal'],
		['object-key', 'const x = { [await Promise.resolve("k")]: 1, async m() {} };', 'await in a computed key of an object literal'],
		['class-key', 'class A {\n\t[await Promise.resolve("k")]() {}\n}\nnew A();', 'await in a computed key of a class'],
		['class-heritage', 'class A extends (await Promise.resolve(Object)) {}\nnew A();', 'await in the heritage of a class'],
		['export', 'export const x = await Promise.resolve(1);', 'await in an exported declaration'],
		['call-callee', '(await Promise.resolve(() => 1))();', 'await in the callee of a call'],
		['beside-function', 'const f = async () => await Promise.resolve(1);\nawait f();', 'a top-level await beside an await in a function'],
		['in-await', 'await Promise.resolve(await Promise.resolve(1));', 'await in the operand of await'],
		['state', 'let x = $state(await Promise.resolve(1));', 'await in the argument of $state', ['off', 'on']],
		['inspect-with', '$inspect(1).with(await Promise.resolve(() => {}));', 'await in the argument of $inspect().with', ['off', 'on']],
		['derived-by-argument', 'const x = $derived.by(await Promise.resolve(() => 1));', 'await in the argument of $derived.by', ['off', 'on']],
		['reactive', 'let x;\n$: x = await Promise.resolve(1);', 'await in a reactive statement', ['off-legacy', 'on-legacy']],
	];
	for (const [key, body, what, only] of forms) add(`script-${key}`, script(body), what, { required: TLA, accepted: [OPTION], only });
	add('script-runes', '<svelte:options runes={true} />\n\n' + script('await Promise.resolve(1);'), 'await in a component with the runes option', {
		required: TLA,
		accepted: [OPTION],
		only: ['off', 'on']
	});
	add('script-options-legacy', '<svelte:options runes={false} />\n\n' + script('await Promise.resolve(1);'), 'await in a component whose svelte:options selects legacy mode', {
		required: TLA,
		accepted: [OPTION],
		only: ['off', 'on']
	});
}

// ---- derived-* ---------------------------------------------------------------------------------
{
	const runes = ['off', 'on'];
	const o = { required: DERIVED, accepted: [OPTION], only: runes };
	const p = 'const p = Promise.resolve(1);\n';
	add('derived-top', script(p + 'const x = $derived(await p);'), 'await as the argument of $derived', o);
	add('derived-nested-expression', script(p + 'const x = $derived([1, (await p) + 1].length);'), 'await nested in the argument of $derived', o);
	add('derived-async-function', script(p + 'async function f() {\n\tconst x = $derived(await p);\n\treturn () => x;\n}\nf();'), 'await in the argument of $derived in an async function', o);
	add('derived-async-arrow', script(p + 'const f = async () => {\n\tconst x = $derived(await p);\n\treturn () => x;\n};\nf();'), 'await in the argument of $derived in an async arrow function', o);
	add('derived-template-function', script(p, '<button onclick={async () => { const x = $derived(await p); return () => x; }}>x</button>'), 'await in the argument of $derived in a function of the template', o);
	add('derived-declaration-tag', script(p, '{#if p}{const x = $derived(await p)}<b>{x}</b>{/if}'), 'await in the argument of $derived in a declaration tag', o);
	add('derived-module-script', `<script module>\n\tconst p = Promise.resolve(1);\n\texport async function f() {\n\t\tconst x = $derived(await p);\n\t\treturn () => x;\n\t}\n</script>\n\n<p>x</p>\n`, 'await in the argument of $derived in the module script', o);
	add('derived-ts', `<script lang="ts">\n\tconst p = Promise.resolve(1);\n\tconst x = $derived((await p) as number);\n</script>\n\n<p>x</p>\n`, 'await in the argument of $derived in TypeScript', o);
	add('derived-use-function', script(p + 'const f = () => {};', '<p use:f={async () => { const x = $derived(await p); return () => x; }}>x</p>'), 'await in the argument of $derived in a function in a use: directive', o);
	// a parameter named `$derived` is not the rune (scope.dollar.params-exempt)
	const s = { required: DERIVED, accepted: [NONE, 'scope.dollar.params-exempt'] };
	add('function-derived-parameter', script('async function g($derived, p) {\n\treturn $derived(await p);\n}\ng((x) => x, 1);'), 'await in an argument of a call of a parameter named $derived', s);
	add('function-derived-parameter-template', script(p, '<p title={typeof (async ($derived) => $derived(await p))}>x</p>'), 'await in an argument of a call of a parameter named $derived in the template', s);
	add('function-derived-by-argument', script(p + 'async function g() {\n\tconst x = $derived.by(await p);\n\treturn () => x;\n}\ng;'), 'await in the argument of $derived.by in an async function', { ...s, accepted: [NONE], only: runes });
	// in legacy mode `$derived` is not a rune: the call subscribes to the store `derived`
	add('derived-store-legacy', script('import { writable } from "svelte/store";\nconst derived = writable((x) => x);\nconst f = async () => $derived(await Promise.resolve(1));\nf();'), 'await in an argument of a call of the store value $derived in an async function', {
		required: DERIVED,
		accepted: [NONE],
		only: ['off-legacy', 'on-legacy']
	});
	const m = { ...o, module: true };
	const ret = '\nexport const get = () => x;\n';
	add('derived-in-module', p + 'const x = $derived(await p);' + ret, 'await in the argument of $derived in a Svelte module', m);
	add('derived-in-module-function', p + 'export async function f() {\n\tconst x = $derived(1 + (await p));\n\treturn () => x;\n}\n', 'await in the argument of $derived in a function of a Svelte module', m);
	add('derived-in-module-class', p + 'export class A {\n\tasync m() {\n\t\tconst x = $derived([await p]);\n\t\treturn () => x;\n\t}\n}\n', 'await in the argument of $derived in a method of a Svelte module', m);
	const n = { required: DERIVED, accepted: [NONE], only: runes, module: true };
	add('function-in-module-derived', p + 'const x = $derived(async () => await p);' + ret, 'await in a function in the argument of $derived in a Svelte module', n);
	add('function-in-module-derived-by', p + 'const x = $derived.by(async () => await p);' + ret, 'await in the callback of $derived.by in a Svelte module', n);
	add('function-in-module-derived-by-argument', p + 'export async function f() {\n\tconst x = $derived.by(await p);\n\treturn () => x;\n}\n', 'await in the argument of $derived.by in an async function of a Svelte module', n);
	add('function-in-module-derived-parameter', 'export async function f($derived, p) {\n\treturn $derived(await p);\n}\n', 'await in an argument of a call of a parameter named $derived in a Svelte module', { ...n, accepted: [NONE, 'scope.dollar.params-exempt'] });
	add('function-in-module-derived-parameter-arrow', 'export const f = async ($derived, p) => $derived([await p]);\n', 'await in an argument of a call of a parameter named $derived of an arrow function of a Svelte module', { ...n, accepted: [NONE, 'scope.dollar.params-exempt'] });
	add('function-in-module-top', 'const y = await Promise.resolve(1);\nconst x = $derived(y);' + ret, 'await at the top level of a Svelte module', n);
	add('function-in-module-state', 'let x = $state(await Promise.resolve(1));' + ret, 'await in the argument of $state at the top level of a Svelte module', n);
}

// ---- position-* --------------------------------------------------------------------------------
{
	const setup = `const get = (value) => Promise.resolve(value);\nconst f = () => {};`;
	/** @type {Array<[string, string, string]>} */
	const forms = [
		['expression-tag', '<p>{await get(1)}</p>', 'an expression tag'],
		['expression-tag-operator', '<p>{1 + (await get(1))}</p>', 'an operand of an expression tag'],
		['expression-tag-sequence', '<p>{(f(), await get(1))}</p>', 'a parenthesized sequence expression'],
		['head-title', '<svelte:head>\n\t<title>{await get("t")}</title>\n</svelte:head>', 'the title in svelte:head'],
		['head-meta', '<svelte:head>\n\t<meta name="x" content={await get("c")} />\n</svelte:head>', 'an attribute of an element in svelte:head'],
		['attribute', '<p title={await get("t")}>x</p>', 'an attribute value'],
		['attribute-parts', '<p title="a {await get("t")} b">x</p>', 'an expression chunk of an attribute value'],
		['spread', '<p {...await get({})}>x</p>', 'a spread attribute'],
		['class-directive', '<p class:a={await get(true)}>x</p>', 'a class: directive'],
		['style-directive', '<p style:color={await get("red")}>x</p>', 'a style: directive'],
		['window', '<svelte:window onresize={await get(f)} />', 'an attribute of svelte:window'],
		['document', '<svelte:document onfocusin={await get(f)} />', 'an attribute of svelte:document'],
		['body', '<svelte:body onfocusin={await get(f)} />', 'an attribute of svelte:body'],
		['boundary', '<svelte:boundary onerror={await get(f)}><p>x</p></svelte:boundary>', 'an attribute of svelte:boundary'],
		['prop', '<Child x={await get(1)} />', 'a prop of a component'],
		['prop-spread', '<Child {...await get({})} />', 'a spread of props of a component'],
		['svelte-element', '<svelte:element this={await get("p")}>x</svelte:element>', 'the this attribute of svelte:element'],
		['if', '{#if await get(true)}<p>x</p>{/if}', 'the condition of an if block'],
		['else-if', '{#if !f}<p>x</p>{:else if await get(true)}<p>y</p>{/if}', 'the condition of an else if branch'],
		['each', '{#each await get([1]) as item}<p>{item}</p>{/each}', 'the collection of an each block'],
		['key', '{#key await get(1)}<p>x</p>{/key}', 'the expression of a key block'],
		['await-block', '{#await await get(1) then x}<p>{x}</p>{/await}', 'the expression of an await block'],
		['html', '{@html await get("x")}', 'an HTML tag'],
		['render', '{#snippet s(x)}<p>{x}</p>{/snippet}\n{@render s(await get(1))}', 'an argument of a render tag'],
		['const', '{#if f}{@const x = await get(1)}<p>{x}</p>{/if}', 'the initializer of a const tag'],
		['nested', '{#if f}{#each [1] as x}<Child><p>{x}{await get(1)}</p></Child>{/each}{/if}', 'an expression tag in nested fragments'],
		['snippet', '{#snippet s()}<p>{await get(1)}</p>{/snippet}\n{@render s()}', 'an expression tag in a snippet'],
		['svelte-element-attribute', '<svelte:element this="p" title={await get("t")}>x</svelte:element>', 'an attribute of svelte:element'],
		['svelte-element-spread', '<svelte:element this="p" {...await get({})}>x</svelte:element>', 'a spread attribute of svelte:element'],
		['svelte-component', '<svelte:component this={await get(null)} />', 'the this attribute of svelte:component'],
		['svelte-component-prop', '<svelte:component this={Child} x={await get(1)} />', 'a prop of svelte:component'],
		['head-title-parts', '<svelte:head>\n\t<title>a {await get("t")} b</title>\n</svelte:head>', 'a part of the title in svelte:head'],
		['style-directive-parts', '<p style:color="r{await get("ed")}">x</p>', 'an expression chunk of a style: directive'],
		['textarea', '<textarea value={await get("x")}></textarea>', 'the value attribute of a textarea element'],
		['render-callee', '{#snippet s(x)}<p>{x}</p>{/snippet}\n{@render (await get(s))(1)}', 'the callee of a render tag'],
		['each-else', '{#each [] as x}{x}{:else}<p>{await get(1)}</p>{/each}', 'an expression tag in the else branch of an each block'],
		['await-then', '{#await get(1) then x}<p>{x}{await get(1)}</p>{/await}', 'an expression tag in the then branch of an await block'],
		['boundary-pending', '<svelte:boundary>\n\t<p>{await get(1)}</p>\n\t{#snippet pending()}<p>x</p>{/snippet}\n</svelte:boundary>', 'an expression tag in a boundary with a pending snippet']
	];
	for (const [key, template, what] of forms) {
		const body = template.includes('Child') ? `import Child from './Child.svelte';\n${setup}` : setup;
		add(`position-${key}`, script(body, template), `await in ${what}`, { required: TEMPLATE, accepted: [POSITIONS, OPTION] });
	}
	// `on:` directives are template expressions that async.suspending.positions does not list
	add('position-on-directive', script(setup, '<button on:click={await get(f)}>x</button>'), 'await in an on: directive', { required: TEMPLATE, accepted: [OPTION] });
	add('position-ts', `<script lang="ts">\n\tconst p: Promise<number> = Promise.resolve(1);\n</script>\n\n<p title={(await p) as any}>{(await p)!}</p>\n`, 'await in template expressions with TypeScript', { required: TEMPLATE, accepted: [POSITIONS, OPTION] });
	add('position-declaration-tag', script(setup, '{#if f}{const x = await get(1)}<p>{x}</p>{/if}'), 'await in a declaration tag', {
		required: 'decl.await.option',
		accepted: ['decl.await.once'],
		only: ['off', 'on']
	});
}

// ---- illegal-* ---------------------------------------------------------------------------------
{
	const setup = `const get = (value) => Promise.resolve(value);\nconst f = () => {};\nlet value = '';\nlet o = {};`;
	const get = `const get = (value) => Promise.resolve(value);\nconst f = () => {};\nlet value = $state('');\nlet o = $state({});`;
	const o = { required: TEMPLATE, accepted: [NONE] };
	/** @type {Array<[string, string, string]>} */
	const forms = [
		['use', '<p use:f={await get(1)}>x</p>', 'the parameter of a use: directive'],
		['use-nested', '<p use:f={{ a: [await get(1)] }}>x</p>', 'an object literal in a use: directive'],
		['transition', '<p transition:f={await get({})}>x</p>', 'the parameters of a transition: directive'],
		['transition-local', '<p transition:f|global={await get({})}>x</p>', 'the parameters of a transition: directive with a modifier'],
		['in', '<p in:f={await get({})}>x</p>', 'the parameters of an in: directive'],
		['out', '<p out:f={{ duration: await get(1) }}>x</p>', 'the parameters of an out: directive'],
		['animate', '{#each [1] as x (x)}<p animate:f={await get({})}>{x}</p>{/each}', 'the parameters of an animate: directive'],
		['attach', '<p {@attach await get(f)}>x</p>', 'an attachment'],
		['attach-component', '<Child {@attach await get(f)} />', 'an attachment of a component'],
		['bind-getter', '<input bind:value={async () => await get(value), (v) => (value = v)} />', 'the body of an async arrow-function getter'],
		['bind-setter', '<input bind:value={() => value, async (v) => (value = await get(v))} />', 'the body of an async arrow-function setter'],
		['bind-setter-block', '<input bind:value={() => value, async (v) => { if (v) { value = await get(v); } }} />', 'a nested block of an async arrow-function setter'],
		['bind-component', '<Child bind:x={() => value, async (v) => { value = await get(v); }} />', 'the setter of a function binding on a component'],
		['bind-this', '<p bind:this={() => value, async (v) => { value = await get(v); }}>x</p>', 'the setter of a function binding of bind:this'],
		['bind-operand', '<input bind:value={() => value, await get((v) => {})} />', 'the second operand of a function binding that is not a function'],
		['bind-computed', '<input bind:value={o[await get("k")]} />', 'a computed member of the target of a binding']
	];
	/** @type {Array<[string, string, string]>} */
	const legal = [
		['use', '<p use:f={async () => await get(1)}>x</p>', 'an async function in a use: directive'],
		['transition', '<p transition:f={{ g: async () => await get(1) }}>x</p>', 'an async function in the parameters of a transition: directive'],
		['attach', '<p {@attach async () => { await get(1); }}>x</p>', 'an async function that is an attachment'],
		['bind-getter-expression', '<input bind:value={async function () { return await get(value); }, (v) => (value = v)} />', 'a getter written as a function expression'],
		['bind-setter-expression', '<input bind:value={() => value, async function (v) { value = await get(v); }} />', 'a setter written as a function expression'],
		['bind-setter-nested', '<input bind:value={() => value, (v) => { const g = async () => { value = await get(v); }; g(); }} />', 'a function in the body of an arrow-function setter'],
		['bind-setter-declaration', '<input bind:value={() => value, (v) => { async function g() { value = await get(v); } g(); }} />', 'a function declaration in the body of an arrow-function setter'],
		['bind-setter-method', '<input bind:value={() => value, (v) => { ({ async m() { await get(v); } }).m(); }} />', 'a method in the body of an arrow-function setter']
	];
	// the whole expression of a `bind:` directive is not a binding target: "rejected with
	// bind_invalid_expression instead"
	add('illegal-bind-whole', script(get, '<input bind:value={await get(value)} />'), 'await as the whole expression of a bind: directive', { ...o, only: ['on'], instead: 'bind_invalid_expression' });
	const child = (/** @type {string} */ t) => (t.includes('<Child') ? `import Child from './Child.svelte';\n` : '');
	for (const [prefix, list, opts] of /** @type {const} */ ([
		['illegal', forms, o],
		['function', legal, { required: TEMPLATE, accepted: [ILLEGAL, NONE] }]
	]))
		for (const [key, template, what] of list) {
			add(`${prefix}-${key}`, script(child(template) + get, template), `await in ${what}`, { ...opts, only: ['off', 'on'] });
			add(`${prefix}-${key}`, script(child(template) + setup, template), `await in ${what}`, { ...opts, only: ['off-legacy', 'on-legacy'] });
		}
}

// ---- function-* --------------------------------------------------------------------------------
{
	const o = { required: TLA, accepted: [NONE] };
	const p = 'const p = Promise.resolve(1);\n';
	/** @type {Array<[string, string, string]>} */
	const scripts = [
		['declaration', p + 'async function f() {\n\treturn await p;\n}\nf();', 'an async function declaration'],
		['expression', p + 'const f = async function () {\n\treturn await p;\n};\nf();', 'an async function expression'],
		['arrow', p + 'const f = async () => await p;\nf();', 'an async arrow function'],
		['method', p + 'const o = {\n\tasync m() {\n\t\tawait p;\n\t}\n};\no.m();', 'an async method of an object literal'],
		['class-method', p + 'class A {\n\tasync m() {\n\t\tawait p;\n\t}\n}\nnew A();', 'an async method of a class'],
		['static-block', p + 'class A {\n\tstatic {\n\t\t(async () => await p)();\n\t}\n}\nnew A();', 'an async function in a class static block'],
		['in-block', p + 'if (p) {\n\tconst f = async () => {\n\t\tfor await (const x of [p]) await x;\n\t};\n\tf();\n}', 'an async function in a nested statement'],
		['generator', p + 'async function* f() {\n\tyield await p;\n}\nf();', 'an async generator']
	];
	for (const [key, body, what] of scripts) add(`function-${key}`, script(body), `await in ${what}`, o);
	const t = { required: TEMPLATE, accepted: [NONE] };
	add('function-handler', script(p, '<button onclick={async () => await p}>x</button>'), 'await in an async event handler of the template', t);
	add('function-tag', script(p, '<p>{(async () => await p)() && 1}</p>'), 'await in an async function in an expression tag', t);
	add('function-prop', script("import Child from './Child.svelte';\n" + p, '<Child x={async function () { return await p; }} />'), 'await in an async function that is a prop', t);
	add('function-const', script(p, '{#if p}{@const f = async () => await p}<p>{typeof f}</p>{/if}'), 'await in an async function in a const tag', t);
	add('function-module-script', '<script module>\n\tconst p = await Promise.resolve(1);\n\tif (p) {\n\t\tawait p;\n\t}\n</script>\n\n<p>{p}</p>\n', 'await at the top level of the module script', o);
	add('function-module-script-function', '<script module>\n\tasync function f() {\n\t\tawait 1;\n\t}\n\tf();\n</script>\n\n<p>x</p>\n', 'await in a function of the module script', o);
	const r = { ...o, only: ['off', 'on'] };
	add('function-derived-by', script(p + 'const x = $derived.by(async () => await p);', '<p>{typeof x}</p>'), 'await in the callback of $derived.by', r);
	add('function-derived-by-block', script(p + 'const x = $derived.by(async () => {\n\tif (p) await p;\n\treturn 1;\n});', '<p>{typeof x}</p>'), 'await in a statement of the callback of $derived.by', r);
	add('function-derived-argument', script(p + 'const x = $derived(async () => await p);', '<p>{typeof x}</p>'), 'await in an async function in the argument of $derived', r);
	add('function-effect', script(p + '$effect(() => {\n\t(async () => await p)();\n});'), 'await in an async function in an effect', r);
}

// ---- option-* ----------------------------------------------------------------------------------
{
	const source = script('const p = Promise.resolve(1);', '<p>{await p}</p>');
	/** @type {Array<[string, any, string]>} */
	const values = [
		['empty', { experimental: {} }, 'await in a component compiled with an empty experimental option'],
		['false', { experimental: { async: false } }, 'await in a component compiled with experimental.async false'],
		['true', { experimental: { async: true } }, 'await in a component compiled with experimental.async true'],
		['string', { experimental: { async: 'true' } }, 'a component compiled with a String for experimental.async'],
		['number', { experimental: { async: 1 } }, 'a component compiled with a Number for experimental.async'],
		['null', { experimental: { async: null } }, 'a component compiled with null for experimental.async']
	];
	for (const [key, options, what] of values)
		// null is falsy, so an `await` would add experimental_async to the error of the option
		cases.push({ name: `option-${key}`, source: key === 'null' ? '<p>x</p>\n' : source, options, what, required: TEMPLATE, accepted: [OPTION, POSITIONS] });
}

// ---- the model ---------------------------------------------------------------------------------

/** @param {any} v @param {any[]} [out] @returns {any[]} */
function jsFragments(v, out = []) {
	if (Array.isArray(v)) v.forEach((x) => jsFragments(x, out));
	else if (v && typeof v === 'object') {
		if (typeof v.kind === 'string' && v.span && typeof v.text === 'string') out.push(v);
		else Object.values(v).forEach((x) => jsFragments(x, out));
	}
	return out;
}

/**
 * The answers for the fragments of the model's abstract syntax: an entry of convert.js for the same
 * expression without its parentheses answers for the fragment with them (as `rekey` of
 * tools/lean-check/unified-run.js).
 * @param {any} component @param {any[]} entries
 */
function rekey(component, entries) {
	const key = (/** @type {any} */ e) => `${e.kind}:${e.span.start}:${e.span.stop}`;
	const have = new Set(entries.map(key));
	const extra = [];
	for (const f of jsFragments(component)) {
		if (have.has(key(f))) continue;
		const chars = [...f.text];
		const best = entries
			.filter((e) => {
				if (e.kind !== f.kind || e.span.start < f.span.start || e.span.stop > f.span.stop) return false;
				const pre = chars.slice(0, e.span.start - f.span.start).join('');
				const post = chars.slice(e.span.stop - f.span.start).join('');
				return /^[\s(]*$/.test(pre) && /^[\s)]*$/.test(post);
			})
			.sort((a, b) => b.span.stop - b.span.start - (a.span.stop - a.span.start))[0];
		if (best) extra.push({ ...best, span: f.span });
	}
	return [...entries, ...extra];
}

const FILENAME = 'main.svelte';
const convs = cases.map((c) => (c.module ? null : convert(c.source, c.options)));
const items = cases.flatMap((c, k) => {
	if (c.module) return [];
	const it = astItem(c.source, { fragments: convs[k].syntax.fragments });
	return [{ ...it, declarations: declarations(c.source, it) }];
});
const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
let next = 0;
const inputs = [];
for (const [k, c] of cases.entries()) {
	if (c.module) {
		// the options that the harness passes to compileModule (tests/harness/compile.js)
		const co = { filename: 'main.svelte.js', generate: 'client', dev: false, ...c.options };
		inputs.push({ ...(await moduleInput(c.source)), side: await moduleSideTable(c.source), compileOptions: optValue(co, co.filename), filtered: [] });
		continue;
	}
	const ast = asts[next++];
	if (!ast.ok) throw new Error(`${c.name}: the model does not parse the source text: ${JSON.stringify(ast)}`);
	const base = convs[k];
	const component = ast.component;
	const sheets = component.styles.map((/** @type {any} */ s) => s.sheet);
	const input = codesInput(
		{
			...base,
			component,
			syntax: { ...base.syntax, fragments: rekey(component, base.syntax.fragments) },
			static: { ...base.static, bound: rekey(component, base.static.bound) }
		},
		c.source,
		c.options,
		{ filename: FILENAME, warnings: [] }
	);
	input.component.styles.forEach((/** @type {any} */ s, /** @type {number} */ i) => (s.sheet = sheets[i]));
	inputs.push({ ...input, es: extInput(input, c.source).es, side: sideTable(c.source) });
}
const outs = run('pkg-08-async-01', inputs);

// ---- the tests ---------------------------------------------------------------------------------

const CHILD = `<script>\n\tlet { x = $bindable(), children, ...rest } = $props();\n</script>\n\n<p>{typeof x} {Object.keys(rest).length}</p>\n{@render children?.()}\n`;
const AWAIT = ['experimental_async', 'legacy_await_invalid', 'illegal_await_expression'];

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
let count = 0;
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	if (r.missingTrees.length) throw new Error(`${c.name}: no syntax tree for ${r.missingTrees}`);
	/** @type {string[]} */
	const errors = [...new Set(r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code))];
	const other = errors.filter((e) => !AWAIT.includes(e));
	const own = errors.filter((e) => AWAIT.includes(e));
	// an options error comes before the source text is read (options.compile.unrecognised)
	const options = other.length === 1 && other[0].startsWith('options_');
	if (c.instead && (other.join() !== c.instead || own.length)) throw new Error(`${c.name}: ${errors}, expected ${c.instead}`);
	if (!options && !c.instead && other.length) throw new Error(`${c.name}: errors of other rules: ${other}`);
	if (!options && !c.instead && [...own].sort().join() !== [...new Set(r.otherAwait)].sort().join())
		throw new Error(`${c.name}: the trees give ${own}, the answers of the oracles ${r.otherAwait}`);
	const code = options || c.instead ? other[0] : r.firstAwait;
	stats[code ?? 'compile'] = (stats[code ?? 'compile'] ?? 0) + 1;
	const legacy = c.options.runes === false;
	const spec =
		code === 'experimental_async'
			? [c.required, ...(legacy || r.mode === 'legacy' ? [ORDER] : []), ...(c.name.startsWith('option-') ? [OPTION] : [])]
			: code === 'legacy_await_invalid'
				? [RUNES]
				: code === 'illegal_await_expression'
					? [ILLEGAL]
					: c.instead
						? ['bind.early.expression', ILLEGAL]
						: options
							? [OPTION, 'options.compile.invalid-value']
							: c.accepted;
	if (c.name.startsWith('derived-store') && code) throw new Error(`${c.name}: ${code}`);
	const opts = Object.keys(c.options).length ? `\tcompileOptions: ${JSON.stringify(c.options)}` : '';
	const lines = [`\tspec: ${JSON.stringify(spec)}`, `\tdescription: ${JSON.stringify(`${c.what} (generated from the Lean model)`)}`, `\tkind: '${code ? 'compile-error' : 'compile'}'`];
	if (opts) lines.push(opts);
	if (code) lines.push(`\terror: { code: '${code}' }`);
	files.set(`${c.name}/${c.module ? 'main.svelte.js' : 'main.svelte'}`, c.source);
	if (c.source.includes('./Child.svelte')) files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/08-async-01.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic/Pkg08Async01.lean, Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n${lines.join(',\n')}\n});\n`
	);
	count++;
});

// ---- the files ---------------------------------------------------------------------------------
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
	console.log(`${KEY}: ${count} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: count, ...stats }, null, 1));
}
