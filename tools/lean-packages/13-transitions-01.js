#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-13-transitions-01) for the early errors of
 * transition and animate directives (sec-transition-directive-early-errors,
 * sec-animate-directive-early-errors) and for animate.else-fallback from the Lean models:
 *
 * - `svelte-model check-transitions` (formal/lean/SvelteStatic/Pkg13Transitions01*.lean), which gives
 *   the codes of `check` with the answers about `await` read from the ECMAScript syntax trees of the
 *   expressions (tools/lean-check/es.js) and, for the errors that depend on the order of the directives, the first
 *   one in source order (`firstError`);
 * - `svelte-model motion-else` (formal/lean/SvelteRender/Pkg13Transitions01*.lean), which runs a
 *   template whose each blocks have `{:else}` fragments on a fake clock.
 *
 * Families:
 *
 * - name-*: directives without a name; value-*: forms of the value of a directive;
 * - order-*: every list of one, two or three transition directives on an element, and lists with
 *   animate directives in a correct and in a wrong place;
 * - component-*: each directive on a component element, `svelte:component` and `svelte:self`;
 * - await-*: `await` expressions in the parameters expression, with and without experimental.async, in
 *   both modes; special-*: directives on svelte:window, svelte:document and svelte:body;
 * - body-*: the significant nodes of the body of a keyed each block, for an element in the body and
 *   for one in the `{:else}` fragment; place-*: an animate directive at each kind of place;
 * - else-run-*: scenarios of an each block with an `{:else}` fragment whose elements have animate
 *   directives (and sometimes a transition). The test installs a layout in which these elements
 *   move at every step, and compares after each step the elements in the document, the inert ones,
 *   those with transition styles and the fixed ones, and at the end the log of the calls and events.
 *
 * The component of the input is the abstract syntax that the model constructs from its own parse of
 * the source text (`svelte-model ast`); the answers of the JavaScript oracles come from
 * tools/lean-check/convert.js. That script reads the parse of the reference, which rejects a
 * directive without a name or with an invalid value; for these tests the answers are those for the
 * script of the component alone. For the other tests the abstract syntax of convert.js must give
 * the same codes. The hypotheses about spans of the theorems (`DistinctDirectives`,
 * `DistinctItems`) are checked on every component.
 *
 * else-run-* leaves out scenarios that write a list that is not empty while an {:else} fragment is
 * outroing: the reference then removes the fragment at once (a defect, sec-annex-f-each-else-outro-again).
 *
 * The specification does not order the codes of two different rules, except for the lists of
 * order-*; no test has several other codes. For the same reason there is no test of a directive
 * without a name on a component element (also `component_invalid_directive`) or on svelte:options
 * (also `svelte_options_invalid_attribute`). The code of an `await` expression in legacy mode with
 * experimental.async is `awaitCode` (async.enable.runes-only).
 *
 *   node tools/lean-packages/13-transitions-01.js [--check]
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
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-13-transitions-01');
const check = process.argv.includes('--check');

const CHILD = `<script>
	let { children } = $props();
</script>

{@render children?.()}
`;

/** @typedef {{ name: string, template: string, options?: any, spec: string[], description: string, ordered?: boolean }} Case */
/** @type {Case[]} */
const cases = [];
const RUNES = { runes: true };
const MODES = /** @type {const} */ ([
	['runes', RUNES],
	['legacy', { runes: false }]
]);

/** The requirement of the package for a kind of directive. @param {string} kind @param {string} rest */
const req = (kind, rest) => `${kind === 'animate' ? 'animate' : 'transition'}.${rest}`;
/** An element with the items at a place that is correct for the kind. @param {string} kind @param {string} items @param {(items: string) => string} [write] */
const placed = (kind, items, write = (i) => `<p ${i}></p>`) => (kind === 'animate' ? `{#each xs as x (x)}${write(items)}{/each}` : write(items));
const KINDS = ['transition', 'in', 'out', 'animate'];
/** @param {string} i */
const dynamic = (i) => `<svelte:element this={'p'} ${i}></svelte:element>`;

// ---- names and values ----------------------------------------------------------------------------
for (const kind of KINDS) {
	/** @type {Array<[string, string]>} */
	const names = [
		['bare', `${kind}:`],
		['modifier', `${kind}:|global`],
		['value', `${kind}:={a}`],
		['modifier-value', `${kind}:|local={a}`],
		['second', `class:c ${kind}: title="t"`],
		['present', `${kind}:f`],
		['present-modifier', `${kind}:f|global`]
	];
	for (const [key, item] of names)
		for (const [mode, options] of MODES)
			cases.push({ name: `name-${kind}-${key}-${mode}`, template: placed(kind, item), options, spec: [req(kind, 'name.missing')], description: `\`${item}\` on an element in ${mode} mode` });
	cases.push({ name: `name-${kind}-svelte-element`, template: placed(kind, `${kind}:`, dynamic), options: RUNES, spec: [req(kind, 'name.missing')], description: `\`${kind}:\` on svelte:element` });

	/** @type {Array<[string, string, string]>} */
	const values = [
		['none', '', 'no value'],
		['expression', '={a}', 'an expression'],
		['object', '={{ x: a }}', 'an object expression'],
		['double', '="{a}"', 'an expression in double quotes'],
		['single', "='{a}'", 'an expression in single quotes'],
		['empty-double', '=""', 'an empty value in double quotes'],
		['empty-single', "=''", 'an empty value in single quotes'],
		['slash', '=/', 'the value /'],
		['text', '=x', 'an unquoted text'],
		['quoted-text', '="x"', 'a quoted text'],
		['quoted-space', '=" "', 'a white space in quotes'],
		['two', '="{a}{b}"', 'two expressions in quotes'],
		['two-unquoted', '={a}{b}', 'two unquoted expressions'],
		['before', '="x{a}"', 'a text and an expression'],
		['after', '="{a} "', 'an expression and a white space'],
		['unquoted-after', '={a}x', 'an unquoted expression and a text']
	];
	for (const [key, value, what] of values) {
		const item = `${kind}:f${value}`;
		cases.push({ name: `value-${kind}-${key}`, template: placed(kind, item), options: RUNES, spec: [req(kind, 'value.invalid')], description: `\`${kind}:\` with ${what}` });
		if (['double', 'empty-double', 'two'].includes(key)) {
			cases.push({ name: `value-${kind}-${key}-legacy`, template: placed(kind, item), options: { runes: false }, spec: [req(kind, 'value.invalid')], description: `\`${kind}:\` with ${what} in legacy mode` });
			cases.push({ name: `value-${kind}-${key}-svelte-element`, template: placed(kind, item, dynamic), options: RUNES, spec: [req(kind, 'value.invalid')], description: `\`${kind}:\` with ${what} on svelte:element` });
		}
	}
}

// ---- the order of the directives -----------------------------------------------------------------
{
	/** The items of a list of kinds, with different names and modifiers. @param {string[]} ks */
	const items = (ks) => ks.map((k, i) => `${k}:${['f', 'g', 'f'][i]}${k === 'animate' ? '' : ['', '|global', '|local'][i]}`).join(' ');
	/** @type {string[][]} */
	const lists = [];
	for (const a of KINDS) {
		lists.push([a]);
		for (const b of KINDS) {
			lists.push([a, b]);
			for (const c of KINDS) lists.push([a, b, c]);
		}
	}
	for (const ks of lists) {
		const n = ks.filter((k) => k === 'animate').length;
		const key = ks.join('-');
		const it = items(ks);
		/** @type {Array<[string, string, string]>} */
		const wheres = n
			? [
					['keyed', `{#each xs as x (x)}<p ${it}></p>{/each}`, 'in a keyed each block'],
					['root', `<p ${it}></p>`, 'outside of an each block'],
					...(ks.length < 3 ? [/** @type {[string, string, string]} */ (['unkeyed', `{#each xs as x}<p ${it}></p>{/each}`, 'in an each block without a key'])] : [])
				]
			: [['element', `<p ${it}></p>`, 'on an element']];
		for (const [where, template, what] of wheres)
			cases.push({ name: `order-${key}-${where}`, template, options: RUNES, ordered: true, spec: [], description: `\`${it}\` ${what}` });
		if (ks.length === 2) {
			cases.push({ name: `order-${key}-svelte-element`, template: placed(n ? 'animate' : 'in', it, dynamic), options: RUNES, ordered: true, spec: [], description: `\`${it}\` on svelte:element` });
			cases.push({ name: `order-${key}-legacy`, template: placed(n ? 'animate' : 'in', it), options: { runes: false }, ordered: true, spec: [], description: `\`${it}\` in legacy mode` });
		}
	}
}

// ---- component elements --------------------------------------------------------------------------
{
	/** @type {Array<[string, string, (i: string) => string]>} */
	const elements = [
		['component', 'a component element', (i) => `<Child ${i} />`],
		['svelte-component', 'svelte:component', (i) => `<svelte:component this={Child} ${i} />`],
		['svelte-self', 'svelte:self', (i) => `{#if a}<svelte:self ${i} />{/if}`],
		['svelte-element', 'svelte:element', dynamic]
	];
	for (const kind of KINDS)
		for (const [key, what, write] of elements)
			for (const [form, item] of [
				['bare', `${kind}:f`],
				['value', `${kind}:f|global={a}`]
			])
				for (const [mode, options] of MODES)
					cases.push({ name: `component-${key}-${kind}-${form}-${mode}`, template: placed(kind, item, write), options, spec: [req(kind, 'component')], description: `\`${item}\` on ${what} in ${mode} mode` });
	cases.push({ name: 'component-two', template: '<Child in:f in:g />', options: RUNES, spec: ['transition.component'], description: 'Two in: directives on a component element' });
}

// ---- await ---------------------------------------------------------------------------------------
{
	const ASYNC = { runes: true, experimental: { async: true } };
	/** @type {Array<[string, string]>} */
	const params = [
		['direct', 'await a'],
		['object', '{ x: await a }'],
		['call', 'h(b, (await a).x)'],
		['computed-key', 'class { [await a] = 1 }'],
		['none', '{ x: a }'],
		['arrow', '{ x: async () => await a }'],
		['function', '{ x: async function () { await a; } }'],
		['method', '{ async x() { return await a; } }'],
		['both', '{ x: async () => await a, y: await b }'],
		['parentheses', '(await a)'],
		['template', '`${await a}`'],
		['called-arrow', '(async () => await a)()'],
		['awaited-arrow', 'await (async () => a)()'],
		['array-arrow', '[async (y = 1) => { for await (const z of a) await z; }]'],
		['class-method', 'class { static async x() { await a; } }'],
		['nested-functions', '() => async () => await a']
	];
	for (const kind of KINDS)
		for (const [key, ex] of params) {
			const item = `${kind}:f={${ex}}`;
			const spec = [req(kind, 'await')];
			cases.push({ name: `await-${kind}-${key}`, template: placed(kind, item), options: ASYNC, spec, description: `\`${item}\` with experimental.async` });
			// the code in legacy mode is that of async.enable.order and async.enable.runes-only (`awaitCode`)
			if (['direct', 'call', 'arrow', 'both'].includes(key)) {
				cases.push({ name: `await-${kind}-${key}-legacy`, template: placed(kind, item), options: { ...ASYNC, runes: false }, spec: [...spec, 'async.enable.runes-only'], description: `\`${item}\` in legacy mode with experimental.async` });
				cases.push({ name: `await-${kind}-${key}-legacy-without-option`, template: placed(kind, item), options: { runes: false }, spec: [...spec, 'async.enable.order'], description: `\`${item}\` in legacy mode without experimental.async` });
				cases.push({ name: `await-${kind}-${key}-inferred`, template: placed(kind, item), options: { experimental: { async: true } }, spec, description: `\`${item}\` with experimental.async and without the option runes` });
			}
			if (key === 'direct') cases.push({ name: `await-${kind}-quoted`, template: placed(kind, `${kind}:f="{${ex}}"`), options: ASYNC, spec, description: `\`${kind}:f="{${ex}}"\` with experimental.async` });
			if (['direct', 'object', 'arrow'].includes(key)) {
				cases.push({ name: `await-${kind}-${key}-without-option`, template: placed(kind, item), options: RUNES, spec, description: `\`${item}\` without experimental.async` });
				cases.push({ name: `await-${kind}-${key}-svelte-element`, template: placed(kind, item, dynamic), options: ASYNC, spec, description: `\`${item}\` on svelte:element with experimental.async` });
			}
		}
}

// ---- the body of the each block ------------------------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const siblings = [
		['alone', '', 'nothing else'],
		['newlines', '\n\t', 'white space'],
		['nbsp', '&nbsp;', 'a no-break space'],
		['bom', '&#65279;', 'U+FEFF'],
		['nel', '&#133;', 'U+0085, which is not white space'],
		['zwsp', '&#8203;', 'U+200B, which is not white space'],
		['comment', '<!-- c -->', 'a comment'],
		['const', '{@const y = x}', 'a const tag'],
		['declaration', '{let y = x}', 'a declaration tag'],
		['insignificant', ' <!-- c -->\n{@const y = x} ', 'a comment, a const tag and white space'],
		['text', 'text', 'a text'],
		['expression', '{x}', 'an expression tag'],
		['html', '{@html x}', 'an html tag'],
		['debug', '{@debug x}', 'a debug tag'],
		['render', '{@render s()}', 'a render tag'],
		['element', '<i></i>', 'another element'],
		['component', '<Child />', 'a component element'],
		['if', '{#if a}{/if}', 'an if block'],
		['snippet', '{#snippet t()}{/snippet}', 'a snippet block']
	];
	const spec = ['animate.placement'];
	const outer = '{#snippet s()}{/snippet}\n';
	for (const [key, text, what] of siblings) {
		const pre = key === 'render' ? outer : '';
		cases.push({ name: `body-${key}-before`, template: `${pre}{#each xs as x (x)}${text}<p animate:f></p>{/each}`, options: RUNES, spec, description: `The body of a keyed each block has ${what} before the element with an animate directive` });
		cases.push({ name: `body-${key}-after`, template: `${pre}{#each xs as x (x)}<p animate:f></p>${text}{/each}`, options: RUNES, spec, description: `The body of a keyed each block has ${what} after the element with an animate directive` });
		cases.push({ name: `body-${key}-else`, template: `${pre}{#each xs as x (x)}<b></b>${text}{:else}<p animate:f></p>{/each}`, options: RUNES, spec: ['animate.else-fallback', ...spec], description: `The body of a keyed each block has ${what} after its element, and the {:else} fragment has an element with an animate directive` });
		cases.push({ name: `body-${key}-in-else`, template: `${outer}{#each xs as x (x)}<b></b>{:else}<p animate:f></p>${text.replaceAll('y = x', 'y = a').replaceAll('{x}', '{a}').replaceAll('@html x', '@html a').replaceAll('@debug x', '@debug a')}{/each}`, options: RUNES, spec: ['animate.else-fallback', ...spec], description: `The {:else} fragment of a keyed each block has ${what} after an element with an animate directive` });
		cases.push({ name: `body-${key}-missing-key`, template: `${pre}{#each xs as x}<p animate:f></p>${text}{/each}`, options: RUNES, spec: ['animate.missing-key'], description: `The body of an each block without a key has ${what} after the element with an animate directive` });
	}
	/** @type {Array<[string, string, string]>} */
	const keys = [
		['key', 'xs as x (x)', 'a key expression'],
		['index-key', 'xs as x, i (i)', 'the index as key expression'],
		['constant-key', 'xs as x (1)', 'a constant key expression'],
		['no-key', 'xs as x', 'no key expression'],
		['no-key-index', 'xs as x, i', 'an index and no key expression'],
		['no-context', 'xs', 'no context pattern'],
		['pattern', '[[1]] as [x] (x)', 'a destructuring pattern and a key expression']
	];
	for (const [key, head, what] of keys)
		for (const [mode, options] of MODES) {
			cases.push({ name: `key-${key}-body-${mode}`, template: `{#each ${head}}<p animate:f></p>{/each}`, options, spec: ['animate.missing-key'], description: `An animate directive in the body of an each block with ${what} in ${mode} mode` });
			cases.push({ name: `key-${key}-else-${mode}`, template: `{#each ${head}}<b></b>{:else}<p animate:f></p>{/each}`, options, spec: ['animate.missing-key', 'animate.else-fallback'], description: `An animate directive in the {:else} fragment of an each block with ${what} in ${mode} mode` });
		}
	/** @type {Array<[string, string]>} */
	const elseCases = [
		['two-elements', '<p animate:f></p><p animate:g={a}></p>'],
		['all-directives', '<p in:f out:g animate:f|m="{a}"></p>text'],
		['svelte-element', dynamic('animate:f')],
		['nested', '<div><p animate:f></p></div>'],
		['if', '{#if a}<p animate:f></p>{/if}'],
		['twice', '<p animate:f animate:g></p>'],
		['each', '{#each xs as y (y)}<p animate:f></p>{:else}<p animate:f></p>{/each}'],
		['each-unkeyed', '{#each xs as y}<p animate:f></p>{/each}']
	];
	for (const [key, text] of elseCases)
		for (const [bodyKey, body] of [
			['empty', ''],
			['one', '<b>{x}</b>']
		])
			cases.push({ name: `else-${key}-${bodyKey}`, template: `{#each xs as x (x)}${body}{:else}${text}{/each}`, options: RUNES, ordered: true, spec: ['animate.else-fallback'], description: `\`${text}\` in the {:else} fragment of a keyed each block` });
}

// ---- places --------------------------------------------------------------------------------------
{
	/** @type {Array<[string, (el: string) => string]>} */
	const places = [
		['root', (el) => el],
		['element', (el) => `<div>${el}</div>`],
		['component', (el) => `<Child>${el}</Child>`],
		['if', (el) => `{#if a}${el}{/if}`],
		['else', (el) => `{#if a}a{:else}${el}{/if}`],
		['each', (el) => `{#each xs as x (x)}${el}{/each}`],
		['each-else', (el) => `{#each xs as x (x)}{x}{:else}${el}{/each}`],
		['each-element', (el) => `{#each xs as x (x)}<div>${el}</div>{/each}`],
		['each-if', (el) => `{#each xs as x (x)}{#if x}${el}{/if}{/each}`],
		['each-key', (el) => `{#each xs as x (x)}{#key x}${el}{/key}{/each}`],
		['each-component', (el) => `{#each xs as x (x)}<Child>${el}</Child>{/each}`],
		['each-unkeyed-element', (el) => `{#each xs as x}<div>${el}</div>{/each}`],
		['each-each', (el) => `{#each xs as x}{#each xs as y (y)}${el}{/each}{/each}`],
		['pending', (el) => `{#await a}${el}{/await}`],
		['then', (el) => `{#await a then i}${el}{/await}`],
		['catch', (el) => `{#await a}a{:catch i}${el}{/await}`],
		['key', (el) => `{#key a}${el}{/key}`],
		['snippet', (el) => `{#snippet s()}${el}{/snippet}`],
		['boundary', (el) => `<svelte:boundary>${el}</svelte:boundary>`],
		['svelte-element', (el) => `<svelte:element this={'div'}>${el}</svelte:element>`]
	];
	/** @type {Array<[string, string, string]>} */
	const items = [
		['animate', 'animate:f', 'animate.placement'],
		['duplicate', 'in:f in:g', 'transition.duplicate'],
		['conflict', 'out:f transition:g', 'transition.conflict']
	];
	for (const [place, write] of places) {
		for (const [key, item, id] of items)
			cases.push({ name: `place-${place}-${key}`, template: write(`<p ${item}></p>`), options: RUNES, spec: place === 'each-else' && key === 'animate' ? ['animate.else-fallback', id] : [id], description: `\`${item}\` in the place "${place}"` });
		cases.push({ name: `place-${place}-component`, template: write('<Child in:f />'), options: RUNES, spec: ['transition.component'], description: `\`in:f\` on a component element in the place "${place}"` });
	}
}

// the rules of an element are those of regular elements and svelte:element: the reference accepts these
for (const el of ['window', 'document', 'body'])
	for (const [key, item, id] of [
		['animate', 'animate:f', 'animate.placement'],
		['duplicate', 'in:f in:g', 'transition.duplicate'],
		['conflict', 'out:f transition:g', 'transition.conflict']
	])
		cases.push({ name: `special-${el}-${key}`, template: `<svelte:${el} ${item} />`, options: RUNES, spec: [id], description: `\`${item}\` on svelte:${el}, which is not a regular element` });

const SCRIPT = `<script>
	import Child from './Child.svelte';
	let { a, b } = {};
	let xs = [];
	function f() {
		return {};
	}
	const g = f;
	const h = f;
</script>
`;
/** @param {Case} c */
const source = (c) => `${SCRIPT}\n${c.template}\n`;

// ---- the static model ----------------------------------------------------------------------------
/** The options of the model. @param {any} o */
const modelOptions = (o) => (o?.experimental?.async ? { ...o, experimentalAsync: true } : { ...o });
let scriptOnly = 0;
const inputs = cases.map((c) => {
	try {
		return { ...extInput(convert(source(c), modelOptions(c.options)), source(c)), whole: true };
	} catch (e) {
		// the reference does not parse the source text (transition.name.missing, transition.value.invalid)
		if (!/^(name|value)-/.test(c.name) || !['directive_missing_name', 'directive_invalid_value'].includes(/** @type {any} */ (e).code)) throw new Error(`${c.name}: ${e}`);
		scriptOnly++;
		return { ...convert(SCRIPT, modelOptions(c.options)), whole: false };
	}
});
const parsed = await runAst(
	cases.map((c, k) => astItem(source(c), { fragments: inputs[k].syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);
/** @param {string} cmd @param {any} x */
const run = (cmd, x) => JSON.parse(execFileSync(BIN, [cmd], { input: JSON.stringify(x), encoding: 'utf8', maxBuffer: 1 << 28 }));
const outs = run(
	'check-transitions',
	parsed.map((p, k) => {
		if (!p.ok) throw new Error(`${cases[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
		const { whole, ...input } = inputs[k];
		return { ...input, component: p.component };
	})
);
const other = run('check', inputs.map(({ whole, ...input }) => input));

/** The spans of the items of all start tags. @param {any} x @param {string[]} out */
function itemSpans(x, out = []) {
	if (Array.isArray(x)) for (const y of x) itemSpans(y, out);
	else if (x && typeof x === 'object') {
		if (Array.isArray(x.attributes))
			for (const i of x.attributes) {
				const [v] = Object.values(i);
				const { span } = v.span ? v : (v.a ?? v.d);
				out.push(`${span.start}-${span.stop}`);
			}
		for (const y of Object.values(x)) itemSpans(y, out);
	}
	return out;
}
parsed.forEach((p, k) => {
	const spans = itemSpans(p.component.fragment);
	if (!spans.length) throw new Error(`${cases[k].name}: no item of a start tag found`);
	if (new Set(spans).size !== spans.length) throw new Error(`${cases[k].name}: two items have the same span (DistinctItems)`);
});

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
/** The errors of `Reported` that depend on the order of the directives. */
const ORDERED = /** @type {Record<string, string>} */ ({
	transition_duplicate: 'transition.duplicate',
	transition_conflict: 'transition.conflict',
	animation_invalid_placement: 'animate.placement',
	animation_missing_key: 'animate.missing-key',
	animation_duplicate: 'animate.duplicate'
});
let tests = 0;
/** The set of codes of an output. @param {any} r */
const codes = (r) => [...new Set(r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code))].sort();
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error || other[k].error) throw new Error(`${c.name}: ${r.error ?? other[k].error}`);
	const errors = codes(r);
	// transition.await, animate.await: the answers about `await` come from the syntax trees
	if (inputs[k].whole && r.missingTrees.length) throw new Error(`${c.name}: no syntax tree for ${r.missingTrees}`);
	const awaits = c.name.startsWith('await-');
	if (awaits && errors.length && !errors.includes(r.awaitCode.code)) throw new Error(`${c.name}: ${errors} without ${r.awaitCode.code}`);
	if (inputs[k].whole && errors.join() !== codes(other[k]).join()) throw new Error(`${c.name}: the abstract syntax of convert.js gives ${JSON.stringify(other[k])}, that of the model ${JSON.stringify(r)}`);
	const first = r.first.map((/** @type {any} */ d) => d.code);
	if (errors.length > 1 && !(awaits && errors.every((e) => ['legacy_await_invalid', 'illegal_await_expression'].includes(e))) && !(c.ordered && first.length === 1 && errors.every((e) => e in ORDERED))) throw new Error(`${c.name}: several codes: ${errors}`);
	const outcome = errors.length > 1 ? (awaits ? r.awaitCode.code : first[0]) : errors[0];
	const spec = [...c.spec];
	if (c.ordered) {
		// the rule that the outcome shows, or the rules that a list of directives satisfies
		if (outcome) spec.push(ORDERED[outcome]);
		else {
			if (/(transition|in|out):/.test(c.template)) spec.push('transition.duplicate', 'transition.conflict');
			if (/animate:/.test(c.template)) spec.push('animate.placement', 'animate.duplicate');
		}
	}
	tests++;
	stats[outcome ?? 'compile'] = (stats[outcome ?? 'compile'] ?? 0) + 1;
	const options = c.options ? `\tcompileOptions: ${JSON.stringify(c.options)}` : '';
	const lines = [`\tspec: ${JSON.stringify([...new Set(spec)])}`, `\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)}`, `\tkind: '${outcome ? 'compile-error' : 'compile'}'`];
	if (options) lines.push(options);
	if (outcome) lines.push(`\terror: { code: '${outcome}' }`);
	files.set(`${c.name}/main.svelte`, source(c));
	if (/Child/.test(source(c))) files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/13-transitions-01.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic/Pkg13Transitions01.lean, Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n${lines.join(',\n')}\n});\n`
	);
});

// ---- the runtime model: else-run-* ---------------------------------------------------------------
/** A pseudorandom number generator (mulberry32). @param {number} s */
function rngOf(s) {
	let a = s >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	const int = (/** @type {number} */ lo, /** @type {number} */ hi) => lo + Math.floor(next() * (hi - lo + 1));
	return {
		int,
		chance: (/** @type {number} */ p) => next() < p,
		pick: (/** @type {any[]} */ xs) => xs[int(0, xs.length - 1)],
		shuffle: (/** @type {any[]} */ xs) => {
			const l = [...xs];
			for (let i = l.length - 1; i > 0; i--) {
				const j = int(0, i);
				[l[i], l[j]] = [l[j], l[i]];
			}
			return l;
		}
	};
}
/** Variables: 0 is the list of the block, 1 that of a nested block, 2 the function reference. */
const FN = 2;
/** @param {number} seed */
function scenario(seed) {
	const rng = rngOf(seed * 7919 + 13);
	const cfgs = [0, 1].map(() => ({ delay: 0, duration: rng.pick([60, 80, 100, 120, 200]), easing: 'linear', css: true, tick: false }));
	let next = 1;
	/** @param {boolean} anim @param {boolean} trans */
	const el = (anim, trans) => ({ el: next++, dirs: trans ? [{ in: true, out: true, global: false, fn: FN }] : [], ...(anim ? { anim: 1 } : {}), kids: [] });
	const body = [el(rng.chance(0.7), rng.chance(0.4))];
	/** @type {any[]} */
	const fallback = [el(true, rng.chance(0.6))];
	if (rng.chance(0.5)) fallback.push(el(rng.chance(0.7), rng.chance(0.5)));
	const nested = rng.chance(0.3);
	if (nested) fallback.push({ each: 1, var: 1, body: [el(true, false)], else: [el(true, rng.chance(0.5))] });
	const list = () => rng.shuffle([1, 2, 3, 4]).slice(0, rng.int(2, 4));
	let cur = [rng.chance(0.5) ? [] : list(), rng.chance(0.5) ? [] : list()];
	const env = [[0, cur[0]], [1, cur[1]], [FN, [0]]];
	/** @type {any[]} */
	const steps = [];
	let t = 0;
	for (let i = 0; i < rng.int(4, 6); i++) {
		// the list of a nested block is written only while the outer list is and stays empty
		const v = nested && cur[0].length === 0 && rng.chance(0.4) ? 1 : 0;
		const val = cur[v].length && rng.chance(0.5) ? [] : list();
		cur[v] = val;
		steps.push({ set: [[v, val]] });
		t += rng.chance(0.4) ? rng.int(10, 50) : rng.int(210, 300);
		steps.push({ until: t });
	}
	steps.push({ until: t + 1000 });
	return { prog: [{ each: 0, var: 0, body, else: fallback }], cfgs, fns: [{ throws: false, deferred: false, cfgs: [0] }], env, steps };
}

/** @param {any[]} ns @returns {any[]} */
const flat = (ns) => ns.flatMap((n) => [n, ...flat(n.kids ?? []), ...flat(n.body ?? []), ...flat(n.else ?? [])]);
/** The component of a scenario. @param {any} sc */
function component(sc) {
	const L = ['<script>', "\timport { installInert } from './inert.js';", "\timport { linear } from 'svelte/easing';", '', '\tinstallInert();', ''];
	L.push('\t/** @param {Element} node @param {string} what */', '\tconst log = (node, what) => console.log(`${node.id}@${performance.now()}:${what}`);');
	sc.cfgs.forEach((/** @type {any} */ c, /** @type {number} */ i) => L.push(`\tconst c${i} = { delay: ${c.delay}, duration: ${c.duration}, easing: ${c.easing}, css: (/** @type {number} */ t) => \`opacity: \${t}\` };`));
	L.push('\t/** @param {Element} node */', '\tfunction f(node) {', "\t\tlog(node, 'call');", '\t\treturn c0;', '\t}');
	L.push('\t/** @param {Element} node @param {{ from: DOMRect, to: DOMRect }} rects */', '\tfunction a(node, { from, to }) {', "\t\tlog(node, 'anim ' + from.top + ' ' + to.top);", '\t\treturn c1;', '\t}', '');
	const vars = flat(sc.prog).some((n) => n.each === 1) ? [0, 1] : [0];
	for (const v of vars) L.push(`\tlet v${v} = $state(${JSON.stringify(sc.env[v][1])});`);
	L.push('</script>', '');
	sc.steps
		.filter((/** @type {any} */ s) => s.set)
		.forEach((/** @type {any} */ s, /** @type {number} */ i) => L.push(`<button onclick={() => { v${s.set[0][0]} = ${JSON.stringify(s.set[0][1])}; }}>s${i}</button>`));
	const events = ['introstart', 'introend', 'outrostart', 'outroend'].map((e) => ` on${e}={(e) => log(e.currentTarget, '${e}')}`).join('');
	L.push('', '<output>');
	/** @param {any[]} ns @param {string} tabs @param {string} suffix */
	const write = (ns, tabs, suffix) => {
		for (const n of ns) {
			if (n.el !== undefined) L.push(`${tabs}<p id="e${n.el}${suffix}"${n.anim !== undefined ? ' animate:a' : ''}${n.dirs.length ? ` transition:f${events}` : ''}>${n.el}</p>`);
			else {
				L.push(`${tabs}{#each v${n.var} as k${n.each} (k${n.each})}`);
				write(n.body, tabs + '\t', `${suffix}-{k${n.each}}`);
				L.push(`${tabs}{:else}`);
				write(n.else, tabs + '\t', suffix);
				L.push(`${tabs}{/each}`);
			}
		}
	};
	write(sc.prog, '\t', '');
	// a sibling: an each block that is the only child of its element is emptied by the reference while its
	// {:else} fragment is outroing (known defect, noted at each.remove-transition; tests/suite/09-control-flow/each-fallback-resume-outro-only-child)
	L.push('\t<hr />', '</output>', '');
	return L.join('\n');
}

const INERT = fs.readFileSync(path.join(ROOT, 'tests/suite/90-formal-render-motion/motion-000/inert.js'), 'utf8');
const RUNS = 24;
/** @type {Record<string, number>} */
const skipped = {};
/** @type {any} */
const seen = { elseShown: 0, elseTransition: 0, bodyAnimated: 0, overlap: 0 };
for (let seed = 1, made = 0; made < RUNS; seed++) {
	if (seed > 400) throw new Error('too few scenarios');
	const sc = scenario(seed);
	const out = run('motion-else', sc);
	if (out.error) throw new Error(`else-run seed ${seed}: ${out.error}`);
	const nodes = flat(sc.prog);
	const bodyIds = nodes.filter((n) => n.each !== undefined).flatMap((n) => n.body).map((n) => n.el);
	/** @param {string} l */
	const id = (l) => Number(l.slice(1).split('-')[0]);
	const isElse = (/** @type {string} */ l) => !bodyIds.includes(id(l));
	const why = out.ops.some((/** @type {any} */ o) => String(o.tick ?? 0).includes('/'))
		? 'a time that is not an integer'
		: out.unfixed.length
			? 'an animated item that is not fixed'
			: !out.ops.some((/** @type {any} */ o) => o.present.some(isElse))
				? 'the {:else} fragment is never shown'
				: out.ops.some((/** @type {any} */ o, /** @type {number} */ i) => o.set && out.ops[i - 1].frozen.some((/** @type {number} */ v) => v === 2 * o.set[0][0]))
					? 'an update inside content that is being removed'
					: out.ops.some((/** @type {any} */ o, /** @type {number} */ i) => o.set && o.set[0][1].length && out.ops[i - 1].inert.some((/** @type {string} */ l) => isElse(l)))
						? 'a list that is not empty is written while an {:else} fragment is outroing'
						: null;
	if (why) {
		skipped[why] = (skipped[why] ?? 0) + 1;
		continue;
	}
	// animate.else-fallback, on the example: no element of an {:else} fragment is animated or fixed
	if (out.logs.some((/** @type {any} */ [l, , e]) => Array.isArray(e) && e[0] === 'anim' && isElse(l)) || out.ops.some((/** @type {any} */ o) => o.fixed.some(isElse))) throw new Error(`else-run seed ${seed}: an {:else} fragment is animated`);
	seen.elseShown += 1;
	if (out.logs.some((/** @type {any} */ [l]) => isElse(l))) seen.elseTransition += 1;
	if (out.logs.some((/** @type {any} */ [, , e]) => Array.isArray(e) && e[0] === 'anim')) seen.bodyAnimated += 1;
	if (out.ops.some((/** @type {any} */ o) => o.present.some(isElse) && o.present.some((/** @type {string} */ l) => !isElse(l)))) seen.overlap += 1;
	let button = 0;
	const ops = out.ops.map((/** @type {any} */ o) => ({
		...(o.set ? { set: button++ } : o.tick !== undefined ? { tick: Number(o.tick) } : {}),
		present: o.present,
		inert: o.inert,
		styled: o.styled,
		fixed: o.fixed
	}));
	/** @type {Record<string, [number, string[]][]>} */
	const expected = {};
	for (const [l, time, e] of out.logs) {
		const text = typeof e === 'string' ? e : e[0] === 'call' ? 'call' : `anim ${e[1]} ${e[2]}`;
		expected[l] ??= [];
		const last = expected[l].at(-1);
		if (last && last[0] === Number(time)) last[1].push(text);
		else expected[l].push([Number(time), [text]]);
	}
	for (const l in expected) for (const g of expected[l]) g[1].sort();
	const name = `else-run-${String(made).padStart(2, '0')}`;
	made++;
	tests++;
	files.set(`${name}/main.svelte`, component(sc));
	files.set(`${name}/inert.js`, INERT);
	files.set(
		`${name}/test.js`,
		`// Generated by tools/lean-packages/13-transitions-01.js from the Lean model of each blocks with an
// {:else} fragment (formal/lean/SvelteRender/Pkg13Transitions01Else.lean, Annex D). Do not edit:
// regenerate.
import { defineTest } from '#harness';
import { uninstallInert } from './inert.js';

/** The observation after the mount and after each step (a button that writes a list, or an animation
 *  frame at a clock time), and the log of each element: [clock time, sorted entries]. */
const ops = ${JSON.stringify(ops)};
const expected = ${JSON.stringify(expected)};
/** The template ids of the elements of each bodies; the other ones are in {:else} fragments. */
const body = ${JSON.stringify(bodyIds)};

export default defineTest({
	spec: ${JSON.stringify(['animate.else-fallback', ...(out.logs.some((/** @type {any} */ [, , e]) => Array.isArray(e) && e[0] === 'anim') ? ['animate.run'] : [])])},
	description: 'Animate directives of elements in the {:else} fragment of a keyed each block have no effect (generated from the Lean model, seed ${seed})',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, raf, logs, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		let step = 0;
		// the items of an each body are rows in the order of their siblings from the same element of the
		// template that are in the flow; an element of an {:else} fragment is elsewhere after each step
		window.Element.prototype.getBoundingClientRect = function () {
			const id = Number(this.id.slice(1).split('-')[0]);
			const flow = [...(this.parentElement?.children ?? [])].filter(
				(c) => Number(c.id.slice(1).split('-')[0]) === id && /** @type {HTMLElement} */ (c).style.position !== 'absolute'
			);
			const top = body.includes(id) ? Math.max(0, flow.indexOf(this)) * 10 : (1 + step++) * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};
		try {
			const buttons = target.querySelectorAll('button');
			const labels = (/** @type {(e: HTMLElement) => boolean} */ f) =>
				[.../** @type {NodeListOf<HTMLElement>} */ (target.querySelectorAll('output p'))]
					.filter(f)
					.map((e) => e.id)
					.sort();
			ops.forEach((/** @type {any} */ op, i) => {
				if (op.set !== undefined) {
					buttons[op.set].click();
					flushSync();
				} else if (op.tick !== undefined) raf.tick(op.tick);
				const at = 'step ' + i + ': ';
				assert.deepEqual(labels(() => true), op.present, at + 'elements in the document');
				assert.deepEqual(labels((e) => e.inert === true), op.inert, at + 'inert elements');
				assert.deepEqual(labels((e) => e.style.opacity !== ''), op.styled, at + 'elements with transition styles');
				assert.deepEqual(labels((e) => e.style.position === 'absolute'), op.fixed, at + 'fixed elements');
			});
			/** @type {Record<string, [number, string[]][]>} */
			const actual = {};
			for (const line of logs) {
				const m = /^(e[\\d-]+)@([\\d.]+):(.*)$/.exec(String(line));
				if (!m) continue;
				const [, el, time, entry] = m;
				actual[el] ??= [];
				const last = actual[el].at(-1);
				if (last && last[0] === Number(time)) last[1].push(entry);
				else actual[el].push([Number(time), [entry]]);
			}
			for (const k in actual) for (const g of actual[k]) g[1].sort();
			assert.deepEqual(actual, expected);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
			uninstallInert();
		}
	}
});
`
	);
}
for (const [k, n] of Object.entries(seen)) if (!n) throw new Error(`no else-run test with ${k}`);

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
	console.log(`90-formal-pkg-13-transitions-01: ${tests} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests, ...stats, scriptOnly, elseRun: { ...seen, skipped } }, null, 1));
}
