#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-91-annex-b-legacy-12) for `let:` directives at run
 * time, `$$slots` and slots filled by snippets (sec-let-directive-runtime, sec-legacy-dollar-slots,
 * sec-legacy-slots-interop) from the Lean model `svelte-model slot-lets`
 * (formal/lean/SvelteRender/Pkg91AnnexBLegacy12*.lean), whose definitions the theorems of the package are
 * about.
 *
 * Every expected value is one of the model: the HTML after the mount and after each click, the server output,
 * and the runtime error that ends a run. Each test that has no error also runs with hydration.
 *
 * The tests named `defect-*` fail in the reference (expected failures, Annex F).
 *
 * Not in the tests: a `let:` directive on a regular element without a `slot` attribute, and a slot whose content
 * renders nothing (both implementation-defined, sec-annex-e-legacy); and a snippet block together with other
 * content for the same slot, on which the specification does not decide.
 *
 * The abstract syntax of a template is that of `svelte/compiler` `parse`: only the parser is taken from the
 * reference.
 *
 *   node tools/lean-packages/91-annex-b-legacy-12.js [--check]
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
const KEY = '90-formal-pkg-91-annex-b-legacy-12';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');
const q = (/** @type {any} */ v) => JSON.stringify(v);

/**
 * A component: the names of its props, the variables of its script, and its template. A case has the components
 * `main` (the root) and others by name; `runes` are the names of those in runes mode.
 * @typedef {{ props?: string[], state?: Record<string, string>, template: string }} Comp
 * @typedef {{ name: string, spec: string[], description: string, comps: Record<string, Comp | string>, runes?: string[], clicks?: number[] }} Case
 */

/** @param {string} s @param {string} [label] */
const button = (s, label = 'x') => `<button onclick={() => { ${s} }}>${label}</button>`;

/** @type {Case[]} */
const cases = [
	// ---- let: on a component element ----
	{
		name: 'let-default', spec: ['legacy.let.default', 'legacy.let.runes-mode'],
		description: 'let:v on a component makes the slot prop v of the slot element that renders the default content available as v everywhere in this content, and follows its changes; the content of a named slot sees the v of the parent',
		comps: {
			main: { state: { v: "'parent'" }, template: `<Child let:v let:w>{v}{w}<b title={v}>{#if w}{v}{/if}</b>{#each [1, 2] as i}<i>{v}{i}</i>{/each}<Box label={v}>{v}</Box><svelte:fragment slot="x">{v}</svelte:fragment></Child>${button("v = 'changed'")}` },
			Child: { state: { n: '1' }, template: `<p><slot v={n} w="w" /></p><p><slot v={n + 10} /></p><p><slot name="x" v="not this" /></p>${button('n += 1', 'n')}` },
			Box: { props: ['label'], template: `<u>{label}<slot /></u>` }
		},
		clicks: [0, 1]
	},
	{
		name: 'let-rename', spec: ['legacy.let.rename'],
		description: 'let:v={a} makes the slot prop v available as a, also when the local name is the name of another slot prop or the slot prop name is a reserved word; the name v is then the one of the parent',
		comps: {
			main: { state: { v: "'parent'" }, template: `<Child let:v={a} let:b={c} let:class={b}>{v}|{a}|{b}|{c}</Child><Child let:v={b} let:b={v}>{v}|{b}</Child>${button("v = 'changed'")}` },
			Child: { state: { n: '1' }, template: `<p><slot v={n} b="b" class="k" /></p>${button('n += 1', 'n')}` }
		},
		clicks: [2, 0]
	},
	{
		name: 'let-destructure', spec: ['legacy.let.destructure'],
		description: 'object and array patterns, nested, with a rest element of an object pattern, keys that are strings, and elisions, give each name its part of the slot prop, undefined for a missing part, and follow the slot prop',
		comps: {
			main: `<Child let:o={{ a, b: c, d: { e, f: [g, h] }, none, ...r }} let:l={[i, { a: j }, k]}>{a}|{c}|{e}|{g}|{h}|{none}|{r.x}{r.y}{r.a}{r.b}|{i}|{j}|{k}|</Child><Child let:o={{ 'b': b, "d": { 'e': s } }} let:l={[, { a: t }, , u]}>{b}|{s}|{t}|{u}</Child>`,
			Child: {
				state: { o: "{ a: 'a', b: 'b', d: { e: 'e', f: ['g', 'h'] }, x: 'x', y: 'y' }", l: "['i', { a: 'j' }]" },
				template: `<p><slot {o} {l} /></p>${button("o = { a: 1, b: 2, d: { e: 3, f: [4] }, none: 5, y: 6 }", 'o')}${button("l = [7, { a: 8 }, 9, 10]", 'l')}`
			}
		},
		clicks: [0, 1, 2, 3]
	},
	// ---- let: on a child with a slot attribute ----
	{
		name: 'let-named-slot', spec: ['legacy.let.named-slot'],
		description: 'a let: directive on an element, a svelte:fragment or a slot element with a slot attribute receives the slot props of the slot that it names, for its own attributes and its content; the children beside it do not see it',
		comps: {
			main: { state: { v: "'parent'" }, template: `<Mid>{v}<p slot="x" let:v title={v}>{v}</p><svelte:fragment slot="y" let:v let:o={{ a: [b] }}>{v}{b}</svelte:fragment></Mid>${button("v = 'changed'")}` },
			Mid: `<Child><slot name="x" slot="x" let:v={w} v={'mid ' + w} /><svelte:fragment slot="y" let:v let:o><slot name="y" {v} {o} /></svelte:fragment><slot /></Child>`,
			Child: { state: { n: '1' }, template: `<slot v="default" /><hr><slot name="x" v={'x' + n} /><hr><slot name="y" v={'y' + n} o={{ a: [n] }} />${button('n += 1', 'n')}` }
		},
		clicks: [0, 1]
	},
	{
		name: 'let-slotted-component', spec: ['legacy.let.slotted-component'],
		description: 'the names of let: directives on a component with a slot attribute have the values of the slot props of that slot in the attributes of the component, before and after the directive, and in its content',
		comps: {
			main: { state: { v: "'parent'" }, template: `<Child><Leaf label={v} slot="x" let:v other={v + '!'}>in {v}</Leaf><svelte:component this={Leaf} slot="y" let:o={{ a }} label={a} {...{ other: a }}><i>{a}{v}</i></svelte:component></Child>${button("v = 'changed'")}` },
			Child: { state: { n: '1' }, template: `<slot v="default">fallback</slot><hr><slot name="x" v={n} /><hr><slot name="y" v="y" o={{ a: n + 10 }} />${button('n += 1', 'n')}` },
			Leaf: { props: ['label', 'other'], template: `<b>{label}{other}<slot /></b>` }
		},
		clicks: [0, 1]
	},
	// ---- let: and children ----
	{
		name: 'let-children-slot', spec: ['legacy.let.children-invalid'],
		description: 'with let: directives on the component or on a svelte:fragment of its default slot, the content is passed as the default slot, and children is a truthy value that is not the content',
		comps: {
			main: `<Child let:v><i>{v}</i></Child><Child><svelte:fragment let:v><i>{v}</i></svelte:fragment></Child><Child let:v> </Child><Child let:v><b slot="x">x</b></Child>`,
			Child: { props: ['children'], template: `<p><slot v="v">none</slot>|{#if children}children{/if}|{$$slots.default}</p>` }
		}
	},
	{
		name: 'let-children-component', spec: ['legacy.let.children-invalid'],
		description: 'with a let: directive on the component, rendering children throws, in the client and on the server',
		comps: { main: `<Child let:v>{v}</Child>`, Child: { props: ['children'], template: `<p>{@render children()}</p>` } }
	},
	{
		name: 'let-children-fragment', spec: ['legacy.let.children-invalid'],
		description: 'with a let: directive on a svelte:fragment of the default slot, rendering children throws, also with an optional call in a component that gets children passed on',
		runes: ['Child', 'Leaf'],
		comps: {
			main: `<Child><b slot="x">x</b><svelte:fragment let:v>{v}</svelte:fragment></Child>`,
			Child: { props: ['children'], template: `<Leaf {children} />` },
			Leaf: { props: ['children'], template: `<p>{@render children?.()}</p>` }
		}
	},
	{
		name: 'let-children-later', spec: ['legacy.let.children-invalid'],
		description: 'the children prop of a component with a let: directive throws only when it is rendered; a component with a let: directive and no default content has no children',
		comps: {
			main: `<Child let:v>{v}</Child><Leaf let:v>\n</Leaf>`,
			Child: { props: ['children'], state: { show: 'false' }, template: `<p>{#if show}{@render children()}{/if}</p>${button('show = true')}` },
			Leaf: { props: ['children'], template: `<i>{@render children?.()}</i>` }
		},
		clicks: [0]
	},
	// ---- $$slots ----
	{
		name: 'slots-children-attribute', spec: ['legacy.slots-object.children-attribute', 'legacy.slot.interop-snippet'],
		description: 'a truthy children attribute, a snippet or any other value, makes $$slots.default true and the slot element renders its fallback content; a falsy one does not',
		comps: {
			main: { state: { on: 'true' }, template: `{#snippet s()}S{/snippet}<Child children={s} /><Child children={1} /><Child children="text" /><Child children={on} /><Child children /><Child children={0} /><Child children="" /><Child children={!on} /><Child children={s}>content</Child><Child children={s}><b slot="x">x</b></Child>` },
			Child: { props: ['children'], template: `<p>{$$slots.default}|{$$slots.children}|{$$slots.x}|<slot>fallback</slot></p>` }
		}
	},
	{
		name: 'slots-children-once', spec: ['legacy.slots-object.children-attribute'],
		description: '$$slots is computed at the initialization of the component: a children attribute that becomes truthy or falsy later does not change it, in a new instance it counts',
		comps: {
			main: { state: { c: '0', d: '1', l: '[1]' }, template: `<Child children={c} /><Child children={d} />{#each l as i}<Child children={c} />{/each}${button('c = 1; d = 0; l = [1, 2]')}` },
			Child: { props: ['children'], template: `<p>{children}:{$$slots.default}<slot>fallback</slot></p>` }
		},
		clicks: [0]
	},
	...[true, false].map((runes) => ({
		name: `slots-runes-${runes ? 'both' : 'child'}`, spec: ['legacy.slots-object.runes'],
		runes: runes ? ['main', 'Child'] : ['Child'],
		description: `in runes mode, $$slots has a property for each snippet block among the children, default for children and for implicit content, and no other, with a parent in ${runes ? 'runes' : 'legacy'} mode`,
		comps: {
			main: `{#snippet s()}s{/snippet}<Child>content</Child><Child>{#snippet children()}c{/snippet}</Child><Child>{#snippet item()}i{/snippet}{#snippet other()}o{/snippet}</Child><Child>{#snippet item()}i{/snippet}text</Child><Child item={s} other={1} /><Child><b slot="item">b</b></Child><Child let:v>{v}</Child><Child />`,
			Child: { state: { n: '0' }, template: `<p>{$$slots.default}|{$$slots.children}|{$$slots.item}|{#if $$slots.other}other{:else}no{/if}</p>` }
		}
	})),
	// ---- snippets as slot content ----
	{
		name: 'interop-snippet', spec: ['legacy.slot.interop-snippet'], runes: ['main'],
		description: 'a slot element whose slot has a snippet block renders the snippet with the slot props object as its first argument and no other: a parameter reads its properties, a pattern destructures it, and both follow the slot props; the body is in the scope of the parent',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child>{#snippet children(props, second)}<i>{a}{props.v}{props.name}{props.none}{#if second}second{/if}</i>{/snippet}{#snippet item({ v, o: [x, y], ...rest })}<b>{a}{v}{x}{y}{rest.w}{rest.v}</b>{/snippet}</Child>${button("a = 'A'")}` },
			Child: { state: { n: '1' }, template: `<slot v={n}>none</slot><hr><slot name="item" v={'i' + n} o={[n, 'y']} {...{ w: 'w' + n }}>none</slot>{#each [1, 2] as i}<slot name="item" v={i} o={[]} />{/each}<slot name="other">fallback</slot><slot name="children">not children</slot>${button('n += 1', 'n')}` }
		},
		clicks: [0, 1]
	},
	{
		name: 'interop-snippet-attribute', spec: ['legacy.slot.interop-snippet'],
		description: 'a snippet that is passed as an attribute does not fill the slot of its name, also next to a snippet block for another slot; the same snippet as a child does',
		comps: {
			main: `{#snippet item()}snippet{/snippet}<Child item={item} /><Child {item}>{#snippet other()}o{/snippet}</Child><Child children={item} /><Child>{#snippet item()}child{/snippet}</Child>`,
			Child: `<p><slot name="item">fallback</slot>|<slot name="other">fallback</slot>|<slot>fallback</slot></p>`
		}
	},
	// ---- slot content as children ----
	...[true, false].map((runes) => ({
		name: `interop-children-${runes ? 'runes' : 'legacy'}`, spec: ['legacy.slot.interop-children'],
		runes: runes ? ['main', 'Child', 'Leaf'] : ['Child', 'Leaf'],
		description: `the default content that a parent in ${runes ? 'runes' : 'legacy'} mode passes is the children snippet of a component in runes mode, without the children of other slots, wherever and however often it is rendered, in the scope of the parent; without content, children is undefined`,
		comps: {
			main: { state: { a: "'a'", n: '1' }, template: `<Child>{a}<b>{n}${button('n += 1')}</b><Leaf>{a}</Leaf><u slot="x">x</u></Child><Leaf /><Leaf> <u slot="x">x</u></Leaf>${button("a = 'A'")}` },
			Child: { props: ['children'], state: { a: "'child'", on: 'true' }, template: `<p>{@render children()}</p>{#if on}<Leaf {children} />{/if}${button('on = !on')}` },
			Leaf: { props: ['children'], template: `<i>{@render children?.()}</i>` }
		},
		clicks: [0, 3, 2, 2]
	})),
	// ---- the reference fails ----
	{
		name: 'defect-let-destructure-defaults', spec: ['legacy.let.destructure'],
		description: 'default values of object and array patterns apply when the part is undefined, and not for null or 0; they are evaluated in the scope of the parent, where they can read the names before them in the pattern',
		comps: {
			main: { state: { d: "'d'" }, template: `<Child let:o={{ a: a = d, b: b = 'no', c: { k: e = 2 } = { k: d } }} let:l={[f = 3, g = 'no', h = f, { m, n = [m, h] } = { m: g }]}>{a}|{b}|{e}|{f}|{g}|{h}|{m}|{n[0]}{n[1]}</Child>${button("d = 'D'")}` },
			Child: { state: { o: '{ b: 0 }', l: '[]' }, template: `<p><slot {o} {l} /></p>${button("o = { a: 'a', b: null, c: {} }; l = [5, 6]", 'o')}` }
		},
		clicks: [1, 0]
	},
	{
		name: 'defect-let-destructure-rest', spec: ['legacy.let.destructure'],
		description: 'the rest element of an array pattern is an array of the elements that are left, which a nested pattern destructures',
		comps: {
			main: `<Child let:l={[a, ...r]}>{a}|{r.length}|{#each r as x}{x}{/each}</Child><Child let:l={[a, ...[, b, ...r]]}>{a}|{b}|{r.length}</Child>`,
			Child: { state: { l: '[1, 2, 3]' }, template: `<p><slot {l} /></p>${button('l = [4]')}` }
		},
		clicks: [0]
	},
	{
		name: 'defect-let-name-hyphen', spec: ['legacy.let.rename', 'legacy.let.syntax'],
		description: 'let:data-x={y} makes the slot prop data-x available as y',
		comps: { main: `<Child let:data-x={y}>{y}</Child>`, Child: `<p><slot data-x="x" /></p>` }
	},
	{
		name: 'defect-interop-snippet-legacy', spec: ['legacy.slot.interop-snippet', 'legacy.slot.props-reactive'],
		description: 'in a legacy-mode parent, the body of a snippet that fills a slot follows the slot props that it reads as properties of its parameter',
		comps: {
			main: `<Child>{#snippet item(props)}{props.v}{/snippet}</Child>`,
			Child: { state: { n: '1' }, template: `<p><slot name="item" v={n} /></p>${button('n += 1')}` }
		},
		clicks: [0]
	},
	{
		name: 'defect-let-slot-default', spec: ['legacy.let.named-slot'],
		description: 'a let: directive on an element with slot="default" receives the slot props of the default slot',
		comps: {
			main: `<Child><p slot="default" let:v>{v}</p></Child>`,
			Child: { state: { n: '1' }, template: `<slot v={n} />${button('n += 1')}` }
		},
		clicks: [0]
	}
];

// ---- the sources ---------------------------------------------------------------------------------
const comp = (/** @type {Comp | string} */ c) => (typeof c === 'string' ? { template: c } : c);

/** @param {Case} c @param {string} name */
function source(c, name) {
	const { props = [], state = {}, template } = comp(c.comps[name]);
	const runes = c.runes?.includes(name);
	const lines = [
		...Object.keys(c.comps).filter((n) => new RegExp(`<${n}\\b|this=\\{${n}\\}`).test(template)).map((n) => `import ${n} from './${n}.svelte';`),
		...(runes ? (props.length ? [`let { ${props.join(', ')} } = $props();`] : []) : props.map((p) => `export let ${p} = undefined;`)),
		...Object.entries(state).map(([n, e]) => `let ${n} = ${runes ? `$state(${e})` : e};`)
	];
	return `<svelte:options runes={${!!runes}} />\n\n${lines.length ? `<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n\n` : ''}${template}\n`;
}

// ---- the model -----------------------------------------------------------------------------------
const inputs = cases.map((c) => {
	const names = Object.keys(c.comps);
	const uses = names.map((n, i) => /** @type {[string, number]} */ ([n, i]));
	return {
		comps: names.map((name, i) => {
			const { props = [], state = {}, template } = comp(c.comps[name]);
			return {
				runes: !!c.runes?.includes(name),
				props,
				state: Object.entries(state),
				fragment: convert(template, { filename: `${name}.svelte` }).component.fragment,
				uses: [...uses, ['svelte:self', i]]
			};
		}),
		clicks: c.clicks ?? []
	};
});
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['slot-lets'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

// ---- the tests -----------------------------------------------------------------------------------
const CODE = 'invalid_default_snippet';
/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error || !r.steps) throw new Error(`${c.name}: ${q(r)}`);
	const steps = [...r.steps];
	const failed = steps.at(-1).error;
	if (failed) steps.pop();
	if (failed !== undefined && failed !== CODE) throw new Error(`${c.name}: ${failed}`);
	if (!steps.length !== (r.server.error === CODE)) throw new Error(`${c.name}: ${q(r)}`);
	/** @type {string[]} */
	const fields = [];
	if (failed) fields.push(`modes: ${q(steps.length ? ['client', 'hydrate'] : ['client', 'server'])}`, `runtimeError: ${q(CODE)}`);
	if (steps.length) {
		fields.push(`html: ${q(steps[0])}`);
		if (!failed) fields.push(`ssrHtml: ${q(r.server)}`);
		else if (r.server !== steps[0]) throw new Error(`${c.name}: the server output differs`);
	}
	if (steps.length && c.clicks) {
		const body = [
			`const click = (n) => flushSync(() => target.querySelectorAll('button')[n].click());`,
			...c.clicks.flatMap((n, i) => [`click(${n});`, ...(i + 1 < steps.length ? [`assert.htmlEqual(target.innerHTML, ${q(steps[i + 1])});`] : [])])
		];
		fields.push(`test({ ${steps.length > 1 ? 'assert, ' : ''}target, flushSync }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}`);
	}
	for (const name of Object.keys(c.comps)) files.set(`${c.name}/${name}.svelte`, source(c, name));
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/91-annex-b-legacy-12.js from the Lean model \`slot-lets\` (Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n\tspec: ${q(c.spec)},\n` +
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
