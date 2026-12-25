#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-22-custom-renderers-02 from the Lean
 * model of formal/lean/SvelteElements/Pkg22CustomRenderers02*.lean (Annex D.12): what is an error and
 * what is accepted in a custom renderer component, the validations that do not apply to it, its
 * styles, and its `textarea` elements.
 *
 *   node tools/lean-packages/22-custom-renderers-02.js [--check] [--model <svelte-model>]
 *
 * - `error-*`: one restricted construct at some place of a template;
 * - `dom-*`: the restricted constructs, and what the relaxed validations report, in DOM components;
 * - `relaxed-*`: the same sources as `dom-*` in custom renderer components;
 * - `allowed-*`: components with every allowed construct, and random ones;
 * - `css-*`: compilations with `css: "injected"`, and mounts of random projects with the components
 *   whose styles are in the document because they are injected, and those whose styles are returned;
 * - `textarea-*`: the tree of a `textarea` on a custom renderer after a mount and updates.
 *
 * The component of the static inputs is the abstract syntax that the model constructs from its own
 * parse of the source text (`ast-int`); the answers of the oracles come from tools/lean-check. For
 * every static input the script also compares the two diagnostics that the model computes (`custom_iff`,
 * `rejected_iff`: `verify`).
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '22-custom-renderers-02';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
if (args.includes('--model')) process.env.SVELTE_MODEL_BIN = args[args.indexOf('--model') + 1];

// after SVELTE_MODEL_BIN is set: front.js reads it when it is loaded
const { convert } = await import('../lean-check/convert.js');
const { astItem, runAst, BIN } = await import('../lean-syntax/front.js');
const { codesInput, warningCodes } = await import('../lean-check/codes.js');
const { extInput } = await import('../lean-check/es.js');
const { a11yCodes, a11yExtras } = await import('../lean-check/a11y.js');
const { sideTable, declarations } = await import('../lean-check/unified.js');

const WARNINGS = warningCodes(ROOT);
const A11Y = a11yCodes(path.join(ROOT, 'formal/lean'));
const FILENAME = '/main.svelte';

/** @param {any[]} inputs */
function model(inputs) {
	const res = spawnSync(BIN, ['elements-pkg-' + KEY], { cwd: ROOT, input: JSON.stringify(inputs), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	const out = JSON.parse(res.stdout);
	inputs.forEach((x, i) => {
		if (out[i]?.error !== undefined) throw new Error(`model: ${out[i].error} for ${JSON.stringify(x).slice(0, 300)}`);
	});
	return out;
}

/** mulberry32 */
function rngOf(s) {
	let a = s >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		chance: (p) => next() < p
	};
}

/* ------------------------------------------------------------------ inputs of the static model */

function jsFragments(v, out = []) {
	if (Array.isArray(v)) v.forEach((x) => jsFragments(x, out));
	else if (v && typeof v === 'object') {
		if (typeof v.kind === 'string' && v.span && typeof v.text === 'string') out.push(v);
		else Object.values(v).forEach((x) => jsFragments(x, out));
	}
	return out;
}

/** The abstract syntax of the sources, by the Lean front end. */
async function parse(sources) {
	const items = sources.map((source) => {
		const conv = convert(source, {});
		const it = astItem(source, { fragments: conv.syntax.fragments });
		return { ...it, declarations: declarations(source, it) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	return asts.map((o, i) => {
		if (!o.ok) throw new Error(`the model rejects: ${sources[i]}`);
		return o.component;
	});
}

/** The inputs of the mode `check`: the fields of `check-unified`, as tools/lean-check/unified-run.js
 *  computes them. The sources of this script have no fragment that the two parsers delimit differently
 *  and no `svelte-ignore` comment, which is checked. */
async function checkInputs(cases) {
	const components = await parse(cases.map((c) => c.source));
	return cases.map(({ source, co }, i) => {
		const options = { filename: FILENAME, generate: 'client', dev: false, ...co };
		const base = convert(source, co);
		const known = new Set(base.syntax.fragments.map((e) => `${e.kind}:${e.span.start}:${e.span.stop}`));
		for (const f of jsFragments(components[i]))
			if (f.kind === 'expression' && !known.has(`${f.kind}:${f.span.start}:${f.span.stop}`)) throw new Error(`no facts for ${f.text} in ${source}`);
		const sheets = components[i].styles.map((s) => s.sheet);
		let input = codesInput({ ...base, component: components[i] }, source, options, { filename: FILENAME, warnings: WARNINGS });
		input.component.styles.forEach((s, k) => (s.sheet = sheets[k]));
		const { text } = a11yExtras(input.component, options, A11Y);
		input = { ...input, es: extInput(input, source).es, text, side: sideTable(source) };
		return { ...input, mode: 'check' };
	});
}

const RELAXED = ['node_invalid_placement', 'node_invalid_placement_ssr', 'element_invalid_self_closing_tag', 'attribute_avoid_is', 'attribute_invalid_property_name', 'textarea_invalid_content'];
const INCOMPATIBLE = 'incompatible_with_custom_renderer';
const codesOf = (ds, severity) => ds.filter((d) => d.severity === severity).map((d) => d.code);

/** The theorems on the outputs: the diagnostics of a custom renderer component are those of the DOM
 *  component without the relaxed ones, and the errors of the restricted constructs. */
function verify(c, r) {
	const custom = typeof r.module === 'object' && r.module?.module !== undefined;
	const key = (d) => JSON.stringify(d);
	const rest = (ds) => ds.filter((d) => d.code !== INCOMPATIBLE && d.code !== 'svelte_options_customrenderer_disabled').map(key);
	const want = custom ? r.dom.filter((d) => !d.code.startsWith('a11y_') && !RELAXED.includes(d.code)) : r.dom;
	if (JSON.stringify(rest(r.diagnostics)) !== JSON.stringify(rest(want))) throw new Error(`${c.name}: the diagnostics differ`);
	const incompatible = r.diagnostics.some((d) => d.code === INCOMPATIBLE);
	if (incompatible && (!custom || r.allowed)) throw new Error(`${c.name}: ${INCOMPATIBLE}`);
	if (c.allowed && !r.allowed) throw new Error(`${c.name}: not a component of allowed constructs`);
	return custom;
}

/* ------------------------------------------------------------------ test files */

const js = (v) => JSON.stringify(v);
function testFile({ spec, description, kind, options, fields = [], imports = [] }) {
	return `import { defineTest } from '#harness';
${imports.map((i) => i + '\n').join('')}
// Generated by tools/lean-packages/${KEY}.js
export default defineTest({
	spec: [${spec.map((s) => `'${s}'`).join(', ')}],
	description: ${js(description)},
	kind: '${kind}',
	compileOptions: { ${options} }${fields.map((f) => ',\n\t' + f).join('')}
});
`;
}

/** The ways to select the renderer: the options, as an object and as source text, and an attribute. */
const SELECT = {
	attribute: { co: { experimental: { customRenderer: true } }, text: 'experimental: { customRenderer: true }', attr: ' customRenderer="./renderer.js"' },
	string: { co: { experimental: { customRenderer: 'pkg/renderer' } }, text: `experimental: { customRenderer: 'pkg/renderer' }`, attr: '' },
	function: { co: { experimental: { customRenderer: () => 'pkg/renderer' } }, text: `experimental: { customRenderer: () => 'pkg/renderer' }`, attr: '' },
	null: { co: { experimental: { customRenderer: 'pkg/renderer' } }, text: `experimental: { customRenderer: 'pkg/renderer' }`, attr: ' customRenderer={null}' },
	true: { co: { experimental: { customRenderer: true } }, text: 'experimental: { customRenderer: true }', attr: '' },
	absent: { co: {}, text: '', attr: '' }
};
const join = (...xs) => xs.filter(Boolean).join(', ');

/** A static case: `script` and `template` in a component whose renderer `select` selects, with other
 *  options `extra`. */
function staticCase({ name, spec, description, select, script = '', template, runes, extra = {}, optionAttrs = '', allowed = false }) {
	const s = SELECT[select];
	const more = { ...(runes === undefined ? {} : { runes }), ...extra };
	const attrs = s.attr + optionAttrs;
	return {
		name,
		spec,
		description,
		allowed,
		source: `${attrs ? `<svelte:options${attrs} />\n` : ''}${script ? `<script>\n${script.trim().split('\n').map((l) => '\t' + l.trim() + '\n').join('')}</script>\n` : ''}${template}\n`,
		co: { ...more, ...s.co },
		options: join(s.text, ...Object.entries(more).map(([k, v]) => `${k}: ${js(v)}`))
	};
}

/* ------------------------------------------------------------------ restricted constructs */

const R = (x) => 'renderer.restrict.' + x;
const SCRIPT = `import { fade } from 'svelte/transition';
import { flip } from 'svelte/animate';
import Child from './Child.svelte';`;
const RUNES = SCRIPT + `\nlet v = $state(''), w = $state(0), node = $state(), xs = $state([1]);\nfunction f() {}`;
const LEGACY = SCRIPT + `\nexport let v = '', w = 0, node = undefined, xs = [1];\nfunction f() {}`;

/** name, requirement, description, template, runes mode, renderer, attributes of svelte:options */
const ERRORS = [
	['bind-value-if', 'bind-element', 'bind:value on an element in an if block', '{#if xs}<box><input bind:value={v} /></box>{/if}', true, 'attribute'],
	['bind-this-each', 'bind-element', 'bind:this on an element in the fallback of an each block', '{#each xs as x}{x}{:else}<box bind:this={node}></box>{/each}', true, 'string'],
	['bind-this-legacy', 'bind-element', 'bind:this on an element, in legacy mode', '<box><i bind:this={node}></i></box>', false, 'attribute'],
	['bind-svelte-element', 'bind-element', 'bind:clientWidth on svelte:element in the content of a component', `<Child><svelte:element this={'box'} bind:clientWidth={w}></svelte:element></Child>`, true, 'function'],
	['bind-this-svelte-element', 'bind-element', 'bind:this on svelte:element in a snippet', `{#snippet s()}<svelte:element this={'box'} bind:this={node}></svelte:element>{/snippet}{@render s()}`, true, 'attribute'],
	['transition-key', 'transition', 'transition: in a key block', '{#key v}<box transition:fade></box>{/key}', true, 'string'],
	['in-await', 'transition', 'in: in the then branch of an await block, in legacy mode', '{#await v then x}<box in:fade={{ duration: 1 }}>{x}</box>{/await}', false, 'function'],
	['out-svelte-element', 'transition', 'out: on svelte:element in svelte:boundary', `<svelte:boundary><svelte:element this={'box'} out:fade|global></svelte:element></svelte:boundary>`, true, 'attribute'],
	['animate', 'animate', 'animate: on the element of a keyed each block', '{#each xs as x (x)}<box animate:flip>{x}</box>{/each}', true, 'attribute'],
	['animate-legacy', 'animate', 'animate: with parameters, in legacy mode', '<box>{#each xs as x (x)}<b animate:flip={{ duration: 1 }}>{x}</b>{/each}</box>', false, 'string'],
	['on-element', 'on-directive', 'on: on an element, in runes mode', '<box><b on:click={f}></b></box>', true, 'attribute'],
	['on-element-legacy', 'on-directive', 'on: on an element, in legacy mode', '<box><b on:click={f}></b></box>', false, 'function'],
	['on-forward-legacy', 'on-directive', 'on: without a handler on svelte:element, in legacy mode', `<svelte:element this={'box'} on:tap></svelte:element>`, false, 'attribute'],
	['on-component', 'on-directive', 'on: on a component, in runes mode', '{#if xs}<Child on:tap={f} />{/if}', true, 'attribute'],
	['on-component-legacy', 'on-directive', 'on: on a component, in legacy mode', '<Child on:tap={f} />', false, 'attribute'],
	['head', 'special-elements', 'svelte:head', '<box></box><svelte:head><meta name="a" content="b" /></svelte:head>', true, 'string'],
	['window-legacy', 'special-elements', 'svelte:window without attributes, in legacy mode', '<svelte:window />', false, 'attribute'],
	['document', 'special-elements', 'svelte:document with an event attribute', '<svelte:document onclick={f} />', true, 'attribute'],
	['body', 'special-elements', 'svelte:body with an action', '<svelte:body use:f />', true, 'function'],
	['css-attribute', 'css-injected', 'a css attribute on svelte:options, with a component without a style element', '<box></box>', true, 'attribute', ' css="injected"'],
	['css-attribute-string', 'css-injected', 'a css attribute on svelte:options, with the renderer of a String option', '<box class="a"></box>\n<style>.a { color: red; }</style>', false, 'string', ' css="injected"']
];

const cases = [];
for (const [name, req, what, template, runes, select, optionAttrs] of ERRORS)
	cases.push(staticCase({ name: 'error-' + name, spec: [R(req)], description: `An error in a custom renderer component: ${what}`, select, script: runes ? RUNES : LEGACY, template, runes, optionAttrs }));

// the same templates together in a DOM component; the special elements only once and at the top level
const TOP = /^<svelte:(window|document|body)|<svelte:head/;
const RESTRICT = ['bind-element', 'transition', 'animate', 'on-directive', 'special-elements', 'css-injected'].map(R);
for (const [select, what] of [['null', 'with customRenderer={null} and a String option'], ['true', 'with the option true'], ['absent', 'without the option']])
	for (const runes of [true, false]) {
		// legacy event directives and event attributes cannot be mixed in one component
		const rows = ERRORS.filter(([name, req, , t]) => req !== 'css-injected' && !(TOP.test(t) && /onclick/.test(t)) && !(runes && /legacy/.test(name)));
		cases.push(
			staticCase({
				name: `dom-restricted-${select}-${runes ? 'runes' : 'legacy'}`,
				spec: [...RESTRICT, R('dom-components')],
				description: `The constructs that custom renderer components reject are accepted in a DOM component ${what}, in ${runes ? 'runes' : 'legacy'} mode`,
				select,
				script: runes ? RUNES : LEGACY,
				template: rows.map((r) => r[3]).join('\n') + '\n<style>:global(b) { color: red; }</style>',
				runes,
				optionAttrs: ' css="injected"'
			})
		);
	}

/* ------------------------------------------------------------------ relaxed validations */

const S = (x) => 'renderer.static.' + x;
/** name, requirements, what, template, other options; the DOM component of each reports something. */
const GROUPS = [
	['a11y-elements', ['no-a11y'], 'accessibility: attributes and structure of elements', '<img src="a.png">\n<a>x</a>\n<h1></h1>\n<div role="buton" aria-hiden="true" tabindex="3"></div>\n<label>x</label>\n<marquee>x</marquee>\n<iframe src="a"></iframe>'],
	['a11y-events', ['no-a11y'], 'accessibility: event attributes, in blocks, components and snippets', '{#if f}<div onclick={f}>x</div>{/if}\n{#each [1] as x}<p onmouseover={f}>{x}</p>{/each}\n<Child><ul onkeydown={f} role="tab"></ul></Child>\n{#snippet s()}<video src="a"></video>{/snippet}{@render s()}'],
	['placement-element', ['no-placement'], 'placement: an element inside an element with the same name', '<a href="x"><b><a href="y">z</a></b></a>'],
	['placement-text', ['no-placement'], 'placement: a text and an expression tag inside table and tr', '<table>text<tbody><tr>{f}</tr></tbody></table>'],
	['placement-block', ['no-placement'], 'placement: elements in blocks inside a paragraph and a form', '<p>{#if f}<div>a</div>{/if}{#each [1] as x}<ul>{x}</ul>{/each}</p>\n<form>{#key f}<form>b</form>{/key}</form>'],
	['self-closing', ['no-self-closing-warning'], 'self-closing elements that are not void', '<div />\n<box />\n{#if f}<span />{/if}\n<b><custom-el /></b>'],
	['attribute-names', ['no-attribute-name-warnings'], 'the attribute names is, className and htmlFor', '<b is="x-b"></b>\n<div className="a">{#if f}<i className={f}></i>{/if}</div>\n<label htmlFor="c"><input id="c"></label>'],
	['textarea', ['textarea'], 'a textarea with a value attribute and a content', '<textarea value="a">b</textarea>\n<div>{#if f}<textarea value={f}>c {f}</textarea>{/if}</div>']
];
const PLAIN = `import Child from './Child.svelte';\nlet { f } = $props();`;
GROUPS.forEach(([name, reqs, what, template], i) => {
	const spec = reqs.map(S);
	const select = ['attribute', 'string', 'function'][i % 3];
	cases.push(staticCase({ name: 'relaxed-' + name, spec, description: `Not reported in a custom renderer component: ${what}`, select, script: PLAIN, template }));
	cases.push(staticCase({ name: 'dom-relaxed-' + name, spec: [...spec, R('dom-components')], description: `The component of the test relaxed-${name}, as a DOM component`, select: i % 2 ? 'null' : 'true', script: PLAIN, template }));
});

/* ------------------------------------------------------------------ allowed constructs */

/** A random component of the constructs of renderer.restrict.allowed (`AllowedComponent`). */
function randomAllowed(rng, i) {
	const runes = i % 3 !== 2;
	let ids = 0;
	const names = ['box', 'div', 'p', 'a', 'button', 'table'];
	const item = (component) => {
		const all = [
			() => `title={v}`,
			() => `{...o}`,
			() => `{@attach f}`,
			...(component ? [() => 'bind:value={v}', () => 'bind:this={node}', () => 'bind:open={() => v, (x) => (v = x)}', () => 'onpick={f}'] : [() => `use:f={v}`, () => 'use:f', () => 'class:on={v}', () => 'style:color="red"', () => 'style:width|important={v}', () => 'onclick={f}', () => `class={['a', { b: v }]}`])
		];
		return rng.pick(all)();
	};
	const items = (component) => {
		const xs = new Set();
		for (let n = rng.int(0, 3); n > 0; n--) xs.add(item(component));
		return [...xs].map((x) => ' ' + x).join('');
	};
	const nodes = (d) => Array.from({ length: rng.int(1, 3) }, () => node(d)).join('');
	const node = (d) => {
		if (d === 0) return rng.pick(['t ', '{v}', '<!-- c -->', '<box />', `<textarea value={v}>x</textarea>`]);
		const n = ++ids;
		const id = 'n' + n;
		switch (rng.int(0, 11)) {
			case 0:
			case 1: {
				const name = rng.pick(names);
				return `<${name}${items(false)}>${nodes(d - 1)}</${name}>`;
			}
			case 2:
				return `<Child${items(true)}>${nodes(d - 1)}</Child>`;
			case 3:
				return `<svelte:element this={v}${items(false)}>${nodes(d - 1)}</svelte:element>`;
			case 4:
				return `<svelte:boundary onerror={f}>${nodes(d - 1)}{#snippet failed(e)}{e}{/snippet}</svelte:boundary>`;
			case 5:
				return `{#if v}${nodes(d - 1)}{:else if o}${nodes(d - 1)}{:else}${nodes(d - 1)}{/if}`;
			case 6:
				return `{#each [1, 2] as ${id}, i${n}${rng.chance(0.5) ? ` (${id})` : ''}}{${id} + i${n}}${nodes(d - 1)}{:else}${nodes(d - 1)}{/each}`;
			case 7:
				return `{#await v}${nodes(d - 1)}{:then ${id}}{${id}}${nodes(d - 1)}{:catch e${n}}{e${n}}{/await}`;
			case 8:
				return `{#key v}${nodes(d - 1)}{/key}`;
			case 9:
				// a slot element and a render tag cannot be in one component (slot_snippet_conflict)
				return runes ? `<box>{#snippet ${id}(x)}{x}${nodes(d - 1)}{/snippet}{@render ${id}(v)}</box>` : `{#if v}<svelte:self>${nodes(d - 1)}</svelte:self>{/if}`;
			case 10:
				return `{#if v}{@const ${id} = v}{${id}}{@debug v}${nodes(d - 1)}{/if}`;
			default:
				return runes ? `<Child.Item${items(true)} />` : `<svelte:component this={Child}${items(true)} /><slot name="${id}">${nodes(d - 1)}</slot>`;
		}
	};
	const template = nodes(3) + nodes(3);
	return staticCase({
		name: `allowed-${String(i + 1).padStart(2, '0')}`,
		spec: [R('allowed'), S('no-a11y'), S('no-placement'), S('no-self-closing-warning'), S('textarea')],
		description: `A random component of allowed constructs, in ${runes ? 'runes' : 'legacy'} mode`,
		select: ['attribute', 'string', 'function'][i % 3],
		script: runes ? `import Child from './Child.svelte';\nlet v = $state(''), node = $state(), o = $state({});\nfunction f() {}` : `import Child from './Child.svelte';\nexport let v = '', node = undefined, o = {};\n$: w = v + 1;\nfunction f() {}`,
		template,
		runes,
		allowed: true
	});
}
/** Every construct of the list of renderer.restrict.allowed once, so that no construct depends on the
 *  random components. */
const ALLOWED_ALL = {
	runes: `<Child bind:value={v} bind:this={node} onpick={f}>{#snippet item(x)}<box>{x}</box>{/snippet}</Child>
<Child.Item bind:open={() => v, (x) => (v = x)} />
<box use:f use:f={v} {@attach f} class:on={v} class:v style:color="red" style:width|important={v} {...o}></box>
<svelte:element this={v} use:f {@attach f} class:on={v} style:color={v} onclick={f}>{v}</svelte:element>
<svelte:boundary onerror={f}>{v}{#snippet pending()}<box></box>{/snippet}{#snippet failed(e)}{e}{/snippet}</svelte:boundary>
{#if v}a{:else if o}b{:else}c{/if}
{#each [1] as x, i (x)}{x}{i}{:else}d{/each}
{#await o}e{:then x}{x}{:catch y}{y}{/await}
{#key v}{@const k = v}{const m = $derived(v)}{let n = $state(v)}{k}{m}{n}<box onclick={() => n++}></box>{@debug v}{/key}
{#snippet s(x)}{x}{/snippet}{@render s(v)}`,
	legacy: `<Child bind:value={v} bind:this={node} let:item><box slot="a">{item}</box><svelte:fragment slot="b" let:x>{x}</svelte:fragment></Child>
<svelte:component this={Child} bind:value={v} bind:this={node} />
{#if v}<svelte:self bind:this={node} />{/if}
<box use:f use:f={v} {@attach f} class:on={v} style:color="red" {...o}></box>
<svelte:element this={v} use:f class:on={v} style:color={v}>{w}</svelte:element>
<svelte:boundary onerror={f}>{v}</svelte:boundary>
<slot name="c" {v}>g</slot>
{#each [1] as x (x)}{@const k = x}{k}{:else}d{/each}
{#await o then x}{x}{/await}
{#key v}{@debug v}{/key}`
};
for (const [mode, template] of Object.entries(ALLOWED_ALL))
	for (const select of ['attribute', 'string']) {
		const runes = mode === 'runes';
		cases.push(
			staticCase({
				name: `allowed-all-${mode}-${select}`,
				spec: [R('allowed')],
				description: `Every construct that custom renderer components allow, in ${mode} mode, with the renderer of ${select === 'attribute' ? 'an attribute' : 'an option'}`,
				select,
				script: runes ? `import Child from './Child.svelte';\nlet v = $state(''), node = $state(), o = $state({});\nfunction f() {}` : `import Child from './Child.svelte';\nexport let v = '', node = undefined, o = {};\n$: w = v + 1;\nfunction f() {}`,
				template,
				runes,
				allowed: true
			})
		);
	}
const RANDOM_ALLOWED = 9;
for (let i = 0; i < RANDOM_ALLOWED; i++) cases.push(randomAllowed(rngOf(910 + i), i));

/* ------------------------------------------------------------------ css: "injected" */

const STYLED = '<box class="a"></box>\n<style>.a { color: red; }</style>';
for (const [name, extra, what] of [
	['css-option', { css: 'injected' }, 'css: "injected"'],
	['css-option-custom-element', { css: 'injected', customElement: true }, 'css: "injected" and customElement: true']
])
	cases.push(staticCase({ name, spec: [R('css-injected'), 'renderer.css.not-injected'], description: `The compile options ${what} are accepted for a custom renderer component`, select: 'string', template: STYLED, extra }));

/** A random project: components that are custom renderer components or not, with a style element or
 *  not, that use each other. */
function randomProject(rng, i) {
	const count = rng.int(4, 6);
	const names = Array.from({ length: count }, (_, k) => (k === 0 ? 'main' : 'C' + k));
	const files = names.map((name, k) => {
		const custom = k > 0 && rng.chance(0.55);
		const later = names.slice(k + 1);
		const uses = later.filter((n, m) => m === 0 || rng.chance(0.5));
		const nodes = uses.flatMap((n) => (rng.chance(0.35) ? [{ el: 'p', children: [{ use: n }] }, { use: n }] : [{ use: n }]));
		nodes.unshift({ el: custom ? 'box' : 'div', children: [{ text: name }] });
		return {
			path: name + '.svelte',
			name,
			custom,
			style: k === 0 ? false : rng.chance(0.8),
			attr: custom ? { text: './renderer.js' } : undefined,
			imports: uses.map((n) => ({ source: `./${n}.svelte`, default: n })),
			nodes
		};
	});
	return { name: `css-mount-${String(i + 1).padStart(2, '0')}`, css: i % 4 === 3 ? 'external' : 'injected', files };
}
const nodeSource = (n) => (n.text !== undefined ? n.text : n.use !== undefined ? `<${n.use} />` : `<${n.el}>${n.children.map(nodeSource).join('')}</${n.el}>`);
const RENDERER_FILE = { path: 'renderer.js', exports: [{ name: 'default', renderer: { id: '1' }, created: true }] };
const RANDOM_PROJECTS = 10;
const projects = [];
for (let seed = 300; projects.length < RANDOM_PROJECTS; seed++) {
	const p = randomProject(rngOf(seed), projects.length);
	const styled = (custom) => p.files.some((f) => f.style && f.custom === custom);
	// a project without styles of both kinds would not distinguish them
	if (styled(true) && styled(false)) projects.push(p);
}
const projectInput = (p) => ({
	mode: 'mount',
	main: 'main.svelte',
	option: { kind: 'true' },
	base: [{ key: 'css', value: { kind: 'string', value: p.css } }],
	files: [...p.files, RENDERER_FILE]
});

const RENDERER = `import { createRenderer } from 'svelte/renderer';

/** The containers of the connections in the DOM, in the order of their creation. */
export const roots = [];

const remove = (node) => {
	if (!node.parent) return;
	node.parent.children.splice(node.parent.children.indexOf(node), 1);
	node.parent = null;
};

const renderer = {
	createFragment: () => ({ type: 'fragment', children: [], parent: null }),
	createElement: (name) => ({ type: 'element', name, attributes: {}, children: [], parent: null }),
	createText: (data) => ({ type: 'text', data, parent: null }),
	createComment: (data) => ({ type: 'comment', data, parent: null }),
	getNodeType: (node) => node.type,
	getText: (node) => node.data,
	setText(node, text) {
		node.data = text;
	},
	getAttribute: (element, name) => element.attributes[name] ?? null,
	setAttribute(element, name, value) {
		element.attributes[name] = value;
	},
	removeAttribute(element, name) {
		delete element.attributes[name];
	},
	hasAttribute: (element, name) => name in element.attributes,
	getFirstChild: (node) => node.children[0] ?? null,
	getLastChild: (node) => node.children.at(-1) ?? null,
	getNextSibling(node) {
		const siblings = node.parent?.children ?? [];
		return siblings[siblings.indexOf(node) + 1] ?? null;
	},
	getParent: (node) => node.parent,
	insert(parent, node, anchor) {
		const nodes = node.type === 'fragment' ? node.children.slice() : [node];
		for (const child of nodes) remove(child);
		const index = anchor ? parent.children.indexOf(anchor) : parent.children.length;
		if (index === -1) throw new Error('anchor is not a child of parent');
		parent.children.splice(index, 0, ...nodes);
		for (const child of nodes) child.parent = parent;
	},
	remove,
	addEventListener() {},
	removeEventListener() {},
	embed() {
		const container = renderer.createFragment();
		roots.push(container);
		return { node: document.createElement('crossing-point'), container, destroy() {} };
	},
	host() {
		const node = renderer.createElement('crossing');
		return { node, container: document.createElement('div'), destroy() {} };
	}
};

/** The children of a node without comments: a text is a String, an element [name, attributes, children]. */
export const show = (node) =>
	node.children
		.filter((child) => child.type !== 'comment')
		.map((child) => (child.type === 'text' ? child.data : [child.name, child.attributes, show(child)]));

export default createRenderer(renderer);
`;

function projectFiles(p, r) {
	const nameOf = (f) => f.replace('.svelte', '');
	const styled = p.files.filter((f) => f.style).map((f) => f.path);
	if (r.count !== r.styles.length || styled.some((f) => r.styles.includes(f) === r.returned.includes(f))) throw new Error(`${p.name}: ${js(r)}`);
	if (p.files.some((f) => f.custom && r.styles.includes(f.path))) throw new Error(`${p.name}: a custom renderer component injects its styles`);
	const files = { 'renderer.js': RENDERER, 'marks.js': MARKS };
	for (const f of p.files) {
		const script = f.imports.map((i) => `import ${i.default} from ${js(i.source)};`);
		if (f.name === 'main') script.push(`import { marks } from './marks.js';`, 'const returned = marks();', '$effect(() => console.log(returned, marks().filter((m) => !returned.includes(m))));');
		files[f.path] =
			(f.attr ? `<svelte:options customRenderer="${f.attr.text}" />\n` : '') +
			(script.length ? `<script>\n${script.map((l) => `\t${l}\n`).join('')}</script>\n` : '') +
			f.nodes.map(nodeSource).join('') +
			'\n' +
			(f.style ? `<style>\n\t:global(.x) { --mark: ${f.name}; }\n</style>\n` : '');
	}
	const custom = p.files.filter((f) => f.custom).map((f) => f.name);
	files['test.js'] = testFile({
		spec: ['renderer.css.not-injected'],
		description: `A mount of a random project with css: ${js(p.css)}: the components whose styles the compiler returns, and those that inject them; ${custom.join(', ')} ${custom.length > 1 ? 'are custom renderer components' : 'is a custom renderer component'}`,
		kind: 'runtime',
		options: `css: '${p.css}', experimental: { customRenderer: true }`,
		fields: [
			`modes: ['client']`,
			`test({ logs, assert }) {
		const [returned, injected] = logs[0];
		assert.deepEqual({ returned, injected }, { returned: ${js(r.returned.map(nameOf).sort())}, injected: ${js(r.styles.map(nameOf).sort())} });
	}`
		]
	});
	return files;
}
const MARKS = `/** The marks of the rules in the style elements of the document, sorted; a style sheet that is there
 *  twice gives its mark twice. */
export const marks = () =>
	[...document.querySelectorAll('style')].flatMap((s) => [...s.textContent.matchAll(/--mark:\\s*(\\w+)/g)].map((m) => m[1])).sort();
`;

/* ------------------------------------------------------------------ textarea */

/** name, description, template (the state is v and w), steps: the values of v and w */
const AREAS = [
	['static', 'a static content with white space at its edges and inside', '<textarea value="a">  b\n\n  c </textarea>', [['', '']]],
	// The line feed that starts the content as written is not content (markup.whitespace.pre-newline). The
	// reference does this only when the content has no expression tag that is updated or evaluated: for a
	// content such as "\nb {w}" it keeps the line feed (sec-annex-f-pre-newline-expression), so no generated test
	// has one.
	['line-feed', 'a content that starts with a line feed, which is not part of it, and with two line feeds, of which one is', '<textarea value="a">\nb</textarea><textarea>\n\n c</textarea><textarea value={v}>{w}\n d</textarea>', [['a', 'x'], ['b', '\ny']]],
	['dynamic', 'a value attribute and a content that contain expression tags, updated separately and together', '<textarea value={v} rows="2">child {w}, {v} </textarea>', [['a', 'b'], ['a', 'c'], ['d', 'c'], ['e', '']]],
	['expression', 'a content that is one expression tag, and no value attribute', '<box><textarea rows="2">{v}</textarea><textarea>{w}</textarea></box>', [['a', '\nb'], ['', 'b']]],
	['blocks', 'textarea elements in an if block, with a content that looks like markup', `{#if v === 'a'}<textarea value={w}>&lt;b>{w}<i></textarea>{:else}<p><textarea>{v}{w}</textarea></p>{/if}`, [['a', 'x'], ['a', 'y'], ['b', 'y'], ['a', 'z']]]
];
const sceneOf = (template) => `<svelte:options customRenderer="./renderer.js" />\n<script>\n\timport { state } from './state.svelte.js';\n\tlet v = $derived(state.v);\n\tlet w = $derived(state.w);\n</script>\n${template}\n`;
const STATE = `export const state = $state({ v: '', w: '' });\n`;

function areaFiles([name, what, template, steps], r) {
	/** a tree of the model as `show` gives it; the attributes sorted by name */
	const show = (n) => (typeof n === 'string' ? n : [n.el, Object.fromEntries(n.attrs), n.kids.map(show)]);
	const at = ([v, w]) => js({ v, w });
	return {
		'renderer.js': RENDERER,
		'state.svelte.js': STATE,
		'Scene.svelte': sceneOf(template),
		'main.svelte': `<script>\n\timport Scene from './Scene.svelte';\n\timport { state } from './state.svelte.js';\n\timport { roots, show } from './renderer.js';\n\n\tObject.assign(state, ${at(steps[0])});\n\texport const set = (values) => Object.assign(state, values);\n\texport const content = () => show(roots.at(-1));\n</script>\n<Scene />\n`,
		'test.js': testFile({
			spec: [S('textarea')],
			description: `The children of a textarea are its children in a custom renderer: ${what}`,
			kind: 'runtime',
			options: 'experimental: { customRenderer: true }',
			fields: [
				`modes: ['client']`,
				`test({ instance, flushSync, assert }) {
		assert.deepEqual(instance.content(), ${js(r[0].map(show))});
${steps
	.slice(1)
	.map((s, i) => `		instance.set(${at(s)});\n		flushSync();\n		assert.deepEqual(instance.content(), ${js(r[i + 1].map(show))});\n`)
	.join('')}	}`
			]
		})
	};
}

/* ------------------------------------------------------------------ output */

/** @type {Map<string, string>} */
const output = new Map();
const add = (name, files) => {
	for (const [f, s] of Object.entries(files)) output.set(`${name}/${f}`, s);
};

const staticResults = model(await checkInputs(cases));
cases.forEach((c, i) => {
	const r = staticResults[i];
	const custom = verify(c, r);
	const errors = [...new Set(codesOf(r.diagnostics, 'error'))];
	const warnings = codesOf(r.diagnostics, 'warning').sort();
	if (/^(relaxed|error|allowed|css)-/.test(c.name) !== custom) throw new Error(`${c.name}: wrong renderer`);
	if (/^error-/.test(c.name) ? js(errors) !== js([INCOMPATIBLE]) : /^(allowed|css|relaxed|dom-restricted)-/.test(c.name) && errors.length)
		throw new Error(`${c.name}: ${js(r.diagnostics)}\n${c.source}`);
	if (errors.length > 1) throw new Error(`${c.name}: the order of ${errors} is not modelled`);
	if (/^dom-relaxed-/.test(c.name) && !errors.length && !warnings.length) throw new Error(`${c.name}: nothing is reported`);
	if (/^css-/.test(c.name) && (r.injected || !r.returned)) throw new Error(`${c.name}: the styles are injected`);
	const file = errors.length
		? { kind: 'compile-error', fields: [`error: { code: '${errors[0]}' }`] }
		: { kind: warnings.length ? 'compile-warning' : 'compile', fields: [`warnings: [${warnings.map((w) => `'${w}'`).join(', ')}]`] };
	add(c.name, { 'main.svelte': c.source, 'test.js': testFile({ ...c, ...file }) });
});

model(projects.map(projectInput)).forEach((r, i) => add(projects[i].name, projectFiles(projects[i], r)));

const areaComponents = await parse(AREAS.map((a) => sceneOf(a[2])));
model(AREAS.map((a, i) => ({ mode: 'textarea', component: areaComponents[i], steps: a[3].map(([v, w]) => [['v', v], ['w', w]]) }))).forEach((r, i) => add('textarea-' + AREAS[i][0], areaFiles(AREAS[i], r)));

if (check) {
	const existing = fs.existsSync(OUT)
		? fs
				.readdirSync(OUT, { recursive: true })
				.map((f) => String(f).split(path.sep).join('/'))
				.filter((f) => fs.statSync(path.join(OUT, f)).isFile())
		: [];
	const problems = [];
	for (const [f, s] of output) {
		if (!existing.includes(f)) problems.push('missing: ' + f);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== s) problems.push('different: ' + f);
	}
	for (const f of existing) if (!output.has(f)) problems.push('extra: ' + f);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${path.relative(ROOT, OUT)} is up to date (${output.size} files)`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, s] of output) {
		const file = path.join(OUT, f);
		fs.mkdirSync(path.dirname(file), { recursive: true });
		fs.writeFileSync(file, s);
	}
	console.log(`wrote ${new Set([...output.keys()].map((f) => f.split('/')[0])).size} tests to ${path.relative(ROOT, OUT)}`);
}
