#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-91-annex-b-legacy-17) for `let:` directives in runes mode
 * (legacy.let.runes-mode) from the Lean model `svelte-model let-modes`
 * (formal/lean/SvelteRender/Pkg91AnnexBLegacy17*.lean): an implementation with signals, in which the derived of a
 * directive has the equality of the mode of its component, and in which only the effects that are dirty run.
 *
 * Every expected value is one of the model: the mode of each component, which it determines from the source text;
 * the compile warnings of all components; the HTML after the mount and after each click; the server output; and
 * the runtime error that ends a run. Each test that has no error also runs with hydration.
 *
 * The model has values, not references. A mutation of an object is written for the model (`model`) as the assignment
 * of an object with the other property.
 *
 * Not in the tests: a mutation in place, by a component in legacy mode, of an object that is no state proxy and that
 * the content of a component in runes mode reads through a `let:` directive. The specification does not say whether
 * the content is updated (the hypothesis `Intact` of the theorems); the reference does not do it. Nor the patterns
 * and the `slot="default"` that the reference gets wrong (sec-annex-f-let-destructure,
 * sec-annex-f-let-default-slot), which the tests of the package 91-annex-b-legacy-12 have.
 *
 *   node tools/lean-packages/91-annex-b-legacy-17.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const KEY = '90-formal-pkg-91-annex-b-legacy-17';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');
const q = (/** @type {any} */ v) => JSON.stringify(v);

/**
 * A component: its mode (`runes`, `legacy`, or `inferred` for runes mode without the option), the names of its
 * props, the variables of its script, its template, and the template for the model, if it is another one. The
 * component `main` is the root.
 * @typedef {{ mode: 'runes' | 'legacy' | 'inferred', props?: string[], state?: Record<string, string>, template: string, model?: string }} Comp
 * @typedef {{ name: string, description: string, spec?: string[], comps: Record<string, Comp>, clicks?: number[] }} Case
 */

/** @param {string} s @param {string} [label] */
const button = (s, label = 'x') => `<button onclick={() => { ${s} }}>${label}</button>`;

const content = '<b title={o.n}>{o.n}</b>{#if o}<i>{o.n}</i>{/if}{#each o.k as k}<u>{k}</u>{/each}{m}';
/** A component whose slot prop `o` is an object that it mutates. @param {'runes' | 'legacy'} mode @returns {Comp} */
const mutating = (mode) => ({
	mode,
	state: { o: '{ n: 1, k: [1] }' },
	template: `<p><slot {o} /></p>${button('o.n += 1', 'n')}${button('o.k[0] = 5', 'k')}`,
	model: `<p><slot {o} /></p>${button('o = { n: o.n + 1, k: o.k }', 'n')}${button('o = { n: o.n, k: [5] }', 'k')}`
});

/** @type {Case[]} */
const cases = [
	{
		name: 'default',
		description: 'in a parent in runes mode, let:v makes the slot prop v of the slot element that renders the default content available as v everywhere in this content, and follows its changes; the content of a named slot sees the v of the parent',
		comps: {
			main: { mode: 'runes', state: { v: "'parent'" }, template: `<Child let:v let:w>{v}{w}<b title={v}>{#if w}{v}{/if}</b>{#each [1, 2] as i}<i>{v}{i}</i>{/each}<Box label={v}>{v}</Box><svelte:fragment slot="x">{v}</svelte:fragment></Child>${button("v = 'changed'")}` },
			Child: { mode: 'legacy', state: { n: '1' }, template: `<p><slot v={n} w="w" /></p><p><slot v={n + 10} /></p><p><slot name="x" v="not this" /></p>${button('n += 1', 'n')}` },
			Box: { mode: 'runes', props: ['label'], template: `<u>{label}<slot /></u>` }
		},
		clicks: [0, 1]
	},
	{
		name: 'inferred',
		description: 'a parent that is in runes mode because it uses a rune gets no warning for let: directives, and reads the slot props of a component in either mode together with its own state',
		comps: {
			main: { mode: 'inferred', state: { a: "'a'" }, template: `<Old let:v>{a}{v}</Old><New let:v={w}>{a}{w}</New>${button("a = 'A'")}` },
			Old: { mode: 'legacy', state: { n: '1' }, template: `<p><slot v={n} /></p>${button('n += 1')}` },
			New: { mode: 'runes', state: { n: '1' }, template: `<p><slot v={n} /></p>${button('n += 1')}` }
		},
		clicks: [0, 1, 2]
	},
	{
		name: 'patterns',
		description: 'in a parent in runes mode, let: directives with another name, with object and array patterns, nested, and with a rest element of an object pattern give each name its part of the slot prop, and follow the slot prop when it is another object',
		comps: {
			main: { mode: 'runes', state: { o: "'parent'" }, template: `<Child let:o={{ a, b: c, d: { e, f: [g, h] }, none, ...r }} let:l={[i, { a: j }]} let:s={t}>{a}|{c}|{e}|{g}|{h}|{none}|{r.x}{r.a}|{i}|{j}|{t}|{o}</Child>` },
			Child: {
				mode: 'legacy',
				state: { o: "{ a: 'a', b: 'b', d: { e: 'e', f: ['g', 'h'] }, x: 'x' }", l: "['i', { a: 'j' }]", s: '0' },
				template: `<p><slot {o} {l} {s} /></p>${button('o = { a: 1, b: 2, d: { e: 3, f: [4] }, none: 5 }', 'o')}${button('l = [7, { a: 8 }]; s = 0', 'l')}`
			}
		},
		clicks: [0, 1]
	},
	{
		name: 'named',
		description: 'in a parent in runes mode, let: directives on an element, a svelte:fragment and a component with a slot attribute receive the slot props of the slot that it names, for their attributes and their content',
		comps: {
			main: { mode: 'runes', state: { v: "'parent'" }, template: `<Child>{v}<p slot="x" let:v title={v}>{v}</p><svelte:fragment slot="y" let:v let:o={{ a: [b] }}>{v}{b}</svelte:fragment><Leaf slot="z" let:v={w} label={w}>{w}{v}</Leaf></Child>${button("v = 'changed'")}` },
			Child: { mode: 'legacy', state: { n: '1' }, template: `<slot v="default" /><hr><slot name="x" v={'x' + n} /><hr><slot name="y" v={'y' + n} o={{ a: [n] }} /><hr><slot name="z" v={'z' + n} />${button('n += 1', 'n')}` },
			Leaf: { mode: 'runes', props: ['label'], template: `<b>{label}<slot /></b>` }
		},
		clicks: [0, 1]
	},
	{
		name: 'state-proxy',
		description: 'the content that a parent in runes mode and one in legacy mode pass to a component in runes mode follows a slot prop that is deeply reactive state, when a property or an element of it is assigned',
		comps: {
			main: { mode: 'runes', state: { m: '0' }, template: `<Child let:o>${content}</Child><Old />` },
			Old: { mode: 'legacy', state: { m: '0' }, template: `<Child let:o>${content}</Child>` },
			Child: mutating('runes')
		},
		clicks: [0, 1, 2, 3]
	},
	{
		name: 'legacy-mutation',
		description: 'the content of a parent in legacy mode follows a slot prop that is an object which a component in legacy mode mutates in place (the derived of the directive uses SafeEquals)',
		spec: ['legacy.slot.props-reactive', 'legacy.let.default'],
		comps: {
			main: { mode: 'legacy', state: { m: '0' }, template: `<Child let:o>${content}</Child>` },
			Child: mutating('legacy')
		},
		clicks: [0, 1]
	},
	{
		name: 'items',
		description: 'in a parent in runes mode, each rendering of a slot element in an each block gives let: directives its own slot props, also for nested components with directives of the same name',
		comps: {
			main: { mode: 'runes', template: `<Child let:v let:o>{v}{o.n}<Inner let:v>{v}{o.n}</Inner></Child>` },
			Child: { mode: 'legacy', state: { l: '[{ n: 1 }, { n: 2 }]' }, template: `{#each l as o}<p><slot v="c" {o} /></p>{/each}${button('l = [{ n: 3 }, { n: 2 }, { n: 4 }]')}` },
			Inner: { mode: 'runes', state: { n: "'i'" }, template: `<i><slot v={n} /></i>` }
		},
		clicks: [0]
	},
	{
		name: 'handlers',
		description: 'in a parent in runes mode, an event handler in the content reads the present value of the binding of a let: directive and writes it to the state of the parent; the slot props follow the state of a component that is itself rendered in slot content',
		comps: {
			main: { mode: 'runes', state: { m: "'-'", v: "'parent'" }, template: `<Child let:v let:o={{ n: k }}>${button('m = v', 'm')}{#if k}${button('m = k', 'k')}{/if}{m}{v}<Child let:v={w}>{v}{w}{m}</Child></Child><i>{v}{m}</i>` },
			Child: { mode: 'legacy', state: { n: '1' }, template: `<div><slot v={n} o={{ n: n + 10 }} /></div>${button('n += 1', 'n')}` }
		},
		clicks: [0, 1, 2, 0, 3, 1, 0]
	},
	{
		name: 'fragments',
		description: 'in a parent in runes mode, let: directives on a svelte:fragment without a slot attribute, and on a slot element that is passed as slot content, receive the slot props, also when the slot is rendered in a branch that is created later',
		comps: {
			main: { mode: 'runes', state: { v: "'parent'" }, template: `<Child><svelte:fragment let:v let:o={{ a }}>{v}{a}{#if v}<b title={a}>{v}</b>{/if}</svelte:fragment><slot name="none" slot="x" let:v={w}>{w}{v}</slot></Child>` },
			Child: { mode: 'legacy', state: { n: '0', o: "{ a: 'a' }" }, template: `<p><slot v={n} {o} /></p>{#if n}<u><slot name="x" v={'x' + n} /></u>{/if}${button("n += 1; o = { a: 'b' }", 'n')}` }
		},
		clicks: [0, 0]
	},
	{
		name: 'children',
		description: 'in a parent in runes mode, content with a let: directive is no children snippet: rendering children throws',
		spec: ['legacy.let.runes-mode', 'legacy.let.children-invalid'],
		comps: {
			main: { mode: 'runes', template: `<Child let:v>{v}</Child>` },
			Child: { mode: 'runes', props: ['children'], state: { show: 'false' }, template: `<p>{#if show}{@render children()}{/if}</p>${button('show = true')}` }
		},
		clicks: [0]
	}
];

// ---- the sources ---------------------------------------------------------------------------------
/** @param {Case} c @param {string} name @param {string} [template] */
function source(c, name, template = c.comps[name].template) {
	const { mode, props = [], state = {} } = c.comps[name];
	const runes = mode !== 'legacy';
	const lines = [
		...Object.keys(c.comps).filter((n) => new RegExp(`<${n}\\b`).test(template)).map((n) => `import ${n} from './${n}.svelte';`),
		...(runes ? (props.length ? [`let { ${props.join(', ')} } = $props();`] : []) : props.map((p) => `export let ${p} = undefined;`)),
		...Object.entries(state).map(([n, e]) => `let ${n} = ${runes ? `$state(${e})` : e};`)
	];
	const options = mode === 'inferred' ? '' : `<svelte:options runes={${runes}} />\n\n`;
	return `${options}${lines.length ? `<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n\n` : ''}${template}\n`;
}

// ---- the model -----------------------------------------------------------------------------------
const inputs = cases.map((c) => {
	const names = Object.keys(c.comps);
	const uses = names.map((n, i) => /** @type {[string, number]} */ ([n, i]));
	return {
		comps: names.map((name) => {
			const { props = [], state = {}, model } = c.comps[name];
			return {
				check: convert(source(c, name), { filename: `${name}.svelte` }),
				props,
				state: Object.entries(state),
				uses,
				...(model ? { fragment: convert(source(c, name, model), { filename: `${name}.svelte` }).component.fragment } : {})
			};
		}),
		clicks: c.clicks ?? []
	};
});
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['let-modes'], { input: q(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

// ---- the tests -----------------------------------------------------------------------------------
const CODE = 'invalid_default_snippet';
/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error || !r.steps) throw new Error(`${c.name}: ${q(r)}`);
	const names = Object.keys(c.comps);
	names.forEach((n, i) => {
		if (r.modes[i] !== (c.comps[n].mode !== 'legacy')) throw new Error(`${c.name}: the mode of ${n} is ${r.modes[i]}`);
	});
	if (r.warnings.some((/** @type {string} */ w) => w !== 'slot_element_deprecated')) throw new Error(`${c.name}: ${q(r.warnings)}`);
	const steps = [...r.steps];
	const failed = steps.at(-1).error;
	if (failed) steps.pop();
	if ((failed !== undefined && failed !== CODE) || !steps.length || r.server.error) throw new Error(`${c.name}: ${q(r)}`);
	/** @type {string[]} */
	const fields = [];
	if (failed) fields.push(`modes: ["client","hydrate"]`, `runtimeError: ${q(CODE)}`);
	fields.push(`warnings: ${q(r.warnings.sort())}`, `html: ${q(steps[0])}`);
	if (!failed) fields.push(`ssrHtml: ${q(r.server)}`);
	else if (r.server !== steps[0]) throw new Error(`${c.name}: the server output differs`);
	if (c.clicks) {
		const body = [
			`const click = (n) => flushSync(() => target.querySelectorAll('button')[n].click());`,
			...c.clicks.flatMap((n, i) => [`click(${n});`, ...(i + 1 < steps.length ? [`assert.htmlEqual(target.innerHTML, ${q(steps[i + 1])});`] : [])])
		];
		fields.push(`test({ ${steps.length > 1 ? 'assert, ' : ''}target, flushSync }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}`);
	}
	for (const name of names) files.set(`${c.name}/${name}.svelte`, source(c, name));
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/91-annex-b-legacy-17.js from the Lean model \`let-modes\` (Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n\tspec: ${q(c.spec ?? ['legacy.let.runes-mode'])},\n` +
			`\tdescription: ${q(`${c.description[0].toUpperCase()}${c.description.slice(1)} (generated from the Lean model)`)},\n\tkind: 'runtime',\n` +
			`${fields.map((f) => `\t${f}`).join(',\n')}\n});\n`
	);
});

// ---- the files -----------------------------------------------------------------------------------
if (check) {
	const present = new Set(
		fs.existsSync(OUT)
			? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
			: []
	);
	/** @type {string[]} */
	const problems = [];
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${KEY}: ${cases.length} tests`);
}
