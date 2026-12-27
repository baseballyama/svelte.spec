#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-10) for spread attributes on the client
 * (sec-spread-attributes, sec-applyspreadattributes), the work package 02-markup-10, from the Lean model
 * (formal/lean/SvelteRender/Pkg02Markup10*.lean, SvelteSSR/Pkg02Markup10*.lean, Annex D): `svelte-model
 * render-spread` applies the merged object of every element for each step, and gives the content attributes, the
 * value, checkedness and defaults, and the attributes of the server output for the first step.
 *
 * The abstract syntax of Page.svelte is that of the Lean front end. A test goes from step to step with a
 * button of main.svelte. The edits of a step (what the user types or checks) are done after its comparison.
 *
 * An empty `value` attribute of an `input` counts as absent, because removing the default value may leave either.
 *
 *   node tools/lean-packages/02-markup-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-02-markup-10';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

/**
 * `steps`: the props of Page.svelte in each step, as expressions. `edits`: what is done after each step.
 * `server`: false when the server output is not compared. `mutate`: the props of Page are properties of one state
 * proxy, and a step assigns and deletes the properties of the object `o` in place instead of replacing it.
 * @typedef {{ name: string, spec: string[], what: string, source: string, steps: Record<string, string>[],
 *   edits?: any[][], modes?: string[], server?: boolean, mutate?: boolean }} Case
 */
/** @type {Case[]} */
const CASES = [
	{
		name: 'merge',
		spec: ['attr.spread.merge', 'attr.spread.removed'],
		what: 'The last attribute or spread property of a name in source order wins, also when a later one appears or disappears',
		source: `<p title="s" {...a} lang={v} {...b}></p>
<p {...a} title="s"></p>
<p {...{ title: v, 'data-x': v }} data-x="y{v}"></p>
<svg viewBox="0 0 1 1" {...a}></svg>`,
		steps: [
			{ a: `{ title: 'a', 'data-x': 1 }`, b: `{ lang: 'b' }`, v: `'v'` },
			{ a: '{ viewBox: "0 0 2 2" }', b: `{ title: 'b', lang: 'c' }`, v: '2' },
			{ a: `{ lang: 'x', title: 0 }`, b: '{}', v: 'null' },
			{ a: 'null', b: 'undefined', v: `'w'` }
		],
		modes: ['client', 'server', 'hydrate']
	},
	{
		name: 'update',
		spec: ['attr.spread.update', 'attr.spread.removed'],
		what: 'A change of a property of the spread state object is applied again, and a deleted property removes its attribute',
		source: `<p {...o} data-n={v}></p>
<input {...o}>`,
		steps: [
			{ o: `{ title: 'a', 'data-x': 1, value: 'u' }`, v: '1' },
			{ o: `{ title: 'b', 'data-x': 1, value: 'u', lang: 'l' }`, v: '1' },
			{ o: `{ 'data-x': 2, value: 'w' }`, v: '2' }
		],
		mutate: true,
		server: false
	},
	{
		name: 'removed',
		spec: ['attr.spread.removed'],
		what: 'The attribute of a property that disappears or becomes undefined or null is removed, whatever kind of property set it',
		source: `<p {...o}></p>
<a {...o}>a</a>
<button {...o}>b</button>
<svg {...o}></svg>`,
		steps: [
			{ o: `{ title: 'a', class: 'c', style: 'color: red;', hidden: true, href: '#x', disabled: true, 'data-x': 1, role: 'r' }` },
			{ o: `{ title: undefined, class: null, hidden: null, href: undefined, disabled: undefined, role: 'r' }` },
			{ o: `{ title: 'b', class: ['d'], style: 'color: blue;', hidden: 1, disabled: 1, 'data-x': 2, role: null }` },
			{ o: '{}' }
		],
		server: false
	},
	{
		name: 'input-clear',
		spec: ['attr.spread.input-clear'],
		what: 'A value or checked that becomes undefined or null, or disappears, clears the control and keeps its default; at the creation the control has its default',
		source: `<input {...o}>
<input {...o} defaultValue="s">
<input type="checkbox" {...c}>
<input type="checkbox" {...c} defaultChecked={true}>
<input {...{ value: undefined, defaultValue: 'u' }}>
<input {...{ defaultValue: 'n', value: null }}>
<input type="checkbox" {...{ defaultChecked: true, checked: undefined }}>
<input type="checkbox" {...{ defaultChecked: true, checked: null }}>
<textarea {...{ defaultValue: 't', value: o.value }}></textarea>`,
		steps: [
			{ o: `{ defaultValue: 'd', value: null }`, c: '{ checked: null }' },
			{ o: `{ defaultValue: 'd', value: 'a' }`, c: '{ checked: true }' },
			{ o: `{ defaultValue: 'd', value: null }`, c: '{ checked: undefined }' },
			{ o: `{ defaultValue: 'd', value: 0 }`, c: '{ checked: 1 }' },
			{ o: `{ defaultValue: 'd' }`, c: '{}' },
			{ o: `{ defaultValue: 'd', value: 'b' }`, c: '{ checked: true }' },
			{ o: `{ defaultValue: 'd', value: undefined }`, c: '{ checked: null }' }
		],
		edits: [[], [[0, 'value', 'typed'], [2, 'checked', false]], []],
		server: false
	},
	{
		name: 'input-unchanged',
		spec: ['attr.spread.input-clear'],
		what: 'A value or checked that stays the same is not applied again when another property changes, so what the user has entered stays',
		source: `<input {...{ value: null, title: v }}>
<input {...{ value: 'a', title: v }}>
<input type="checkbox" {...{ checked: null, title: v }}>
<input type="checkbox" {...{ checked: true, title: v }}>
<textarea {...{ value: null, title: v }}></textarea>`,
		steps: [{ v: `'t'` }, { v: `'u'` }, { v: `'w'` }],
		edits: [[[0, 'value', 'x'], [1, 'value', 'y'], [2, 'checked', true], [3, 'checked', false], [4, 'value', 'z']], [[0, 'value', 'x2']], []],
		server: false
	},
	{
		name: 'boolean',
		spec: ['attr.spread.boolean'],
		what: 'A boolean name with a value that is no String is present exactly if the value is truthy',
		source: `<input {...{ disabled: v, readonly: v, REQUIRED: v, multiple: v }}>
<button {...{ disabled: v, formnovalidate: v }}>b</button>
<form {...{ novalidate: v }}></form>
<video {...{ loop: v, controls: v }}></video>
<select {...{ multiple: 1 }}><option {...{ selected: v, disabled: v }}>a</option></select>
<ol {...{ hidden: v }} reversed={v}></ol>`,
		steps: [{ v: 'true' }, { v: 'false' }, { v: '1' }, { v: '0' }, { v: '[]' }, { v: 'null' }, { v: 'true' }, { v: 'undefined' }]
	},
	{
		name: 'boolean-string',
		spec: ['attr.spread.boolean-string'],
		what: 'A boolean name with a String value is present, also with the empty String, and also when it is no spread property',
		source: `<input {...{ disabled: v, readonly: v }} required="">
<button disabled={v} {...{ title: 't' }}>b</button>
<input {...{ disabled: false }} disabled="">`,
		steps: [{ v: `''` }, { v: 'false' }, { v: `''` }, { v: `'x'` }],
		modes: ['client', 'hydrate']
	},
	{
		name: 'boolean-string-server',
		spec: ['attr.spread.boolean-string'],
		what: 'The server writes a boolean name with an empty String value, of a spread attribute or next to one, as the name with the empty value',
		source: `<input {...o} disabled="" autofocus="">
<input {...{ DISABLED: v, required: null }} readonly={v}>
<select {...{ title: 0 }}><option {...o} selected={v}>a</option></select>
<svg {...{ required: v }}><g disabled="" {...o}></g></svg>`,
		steps: [{ o: `{ required: '', disabled: false, multiple: 0 }`, v: `''` }],
		modes: ['server']
	},
	{
		name: 'skipped',
		spec: ['attr.spread.skipped'],
		what: 'Properties whose names start with $$ and functions are no attributes',
		source: `<p {...{ $$x: v, $$slots: 'a', 'data-f': f, foo: f, 'data-a': v }}></p>
<svg {...{ $$x: v, 'data-f': f, 'data-a': v }}></svg>`,
		steps: [{ v: '1', f: '() => 1' }, { v: `'b'`, f: `'s'` }, { v: '2', f: '() => 2' }]
	},
	{
		name: 'skipped-server',
		spec: ['attr.spread.skipped'],
		what: 'The server omits a function also for the name of a property of the element',
		source: `<p {...{ title: f, lang: f, hidden: f, 'data-a': 1 }}></p>
<input {...{ $$x: 1, value: f, required: f, 'data-a': 2 }}>
<svg {...{ $$x: 1, viewBox: f, foo: f, 'data-a': 3 }}></svg>`,
		steps: [{ f: '() => 1' }],
		modes: ['server']
	},
	{
		name: 'value',
		spec: ['attr.spread.value'],
		what: 'A spread value is the value property, also after an edit, and not a content attribute',
		source: `<input {...{ value: v }}>
<input type="number" {...{ value: v }}>
<textarea {...{ value: v }}></textarea>
<progress {...{ value: n, max: 9 }}></progress>
<input {...{ value: v, defaultValue: 'd' }}>`,
		steps: [{ v: `'a'`, n: '0' }, { v: '12', n: '3' }, { v: `''`, n: '4' }, { v: 'false', n: '0' }],
		edits: [[[0, 'value', 'typed'], [2, 'value', 'typed']], [[4, 'value', 'typed']]],
		server: false
	},
	{
		name: 'class',
		spec: ['attr.class.spread'],
		what: 'A truthy class of a spread object is converted with ToClassValue, and a falsy one to a String',
		source: `<p {...{ class: v }}></p>
<svg class="s" {...{ class: v }}></svg>
<p {...{ class: 'x' }} class={v}></p>`,
		steps: [
			{ v: `['a', { b: 1, c: 0 }, null]` },
			{ v: '{ d: true, e: null }' },
			{ v: '0' },
			{ v: `'f  g'` },
			{ v: `[]` },
			{ v: 'false' },
			{ v: 'undefined' }
		],
		modes: ['client', 'hydrate']
	}
];

/** @param {string} cmd @param {unknown} input */
const model = (cmd, input) =>
	JSON.parse(execFileSync(BIN, [cmd], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 26 }));

/** A JavaScript literal. @param {unknown} v */
const lit = (v) => JSON.stringify(v).replaceAll('<', '\\x3C').replaceAll('/', '\\/');
/** @param {unknown[]} l @param {string} [ind] */
const lines = (l, ind = '') => `[\n${l.map((x) => `${ind}\t${lit(x)}`).join(',\n')}\n${ind}]`;

const HEAD = `// Generated by tools/lean-packages/02-markup-10.js from the Lean model. Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} */
const files = new Map();
/** @type {string[]} */
const problems = [];
const asts = await runAst(CASES.map((c) => astItem(c.source)));
const outs = model(
	'render-spread',
	CASES.map((c, i) => ({
		fragment: asts[i].component.fragment,
		steps: c.steps.map((s) => Object.entries(s)),
		edits: c.edits ?? null
	}))
);

for (const [i, c] of CASES.entries()) {
	const out = outs[i];
	if (out.error) {
		problems.push(`${c.name}: ${out.error}`);
		continue;
	}
	const names = [...new Set(c.steps.flatMap((s) => Object.keys(s)))];
	const props = c.steps.map((s) => `\t\t{ ${Object.entries(s).map(([n, v]) => `${n}: ${v}`).join(', ')} }`).join(',\n');
	files.set(`${c.name}/Page.svelte`, `${names.length ? `<script>\n\tlet { ${names.join(', ')} } = $props();\n</script>\n\n` : ''}${c.source}\n`);
	files.set(
		`${c.name}/main.svelte`,
		`<script>
	import Page from './Page.svelte';
	const steps = [
${props}
	];
	${
			c.mutate
				? `let i = 0;
	const props = $state({ ...steps[0], o: { ...steps[0].o } });
	function step() {
		const { o, ...rest } = steps[++i];
		Object.assign(props, rest);
		for (const k in props.o) if (!(k in o)) delete props.o[k];
		Object.assign(props.o, o);
	}`
				: 'let i = $state(0);'
		}
</script>

<output>${c.mutate ? '<Page {...props} />' : '<Page {...steps[i]} />'}</output>
<button onclick={${c.mutate ? 'step' : '() => i++'}}>next</button>
`
	);
	const server = c.server !== false;
	if (server && out.server.includes(null)) {
		problems.push(`${c.name}: the server output is outside the model`);
		continue;
	}
	const usesEdits = c.edits?.some((e) => e.length);
	const steps = out.steps.map((s, j) => ({
		elements: s.map((e) => ({
			attrs: e.attrs.filter(([x, n, v]) => !(!x && n === 'value' && v === '')).map(([x, n, v]) => (x ? [n, v, 'xlink'] : [n, v])),
			...(Object.keys(e.form).length ? { form: e.form } : {})
		})),
		...(c.edits?.[j]?.length ? { edits: c.edits[j] } : {})
	}));
	files.set(
		`${c.name}/test.js`,
		`${HEAD}
/** For each step and each element of Page.svelte: its attributes and its state as a form control (\`svelte-model render-spread\`). */
const steps = ${lines(steps)};
${server ? `/** The attributes of each start tag of the server output. */\nconst server = ${lines(out.server)};\n` : ''}
const byName = (a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0);
const attributes = (el) =>
	[...el.attributes]
		.filter((a) => !(a.name === 'value' && a.value === ''))
		.map((a) => (a.namespaceURI === 'http://www.w3.org/1999/xlink' ? [a.name, a.value, 'xlink'] : [a.name, a.value]))
		.sort(byName);

export default defineTest({
	spec: ${lit(c.spec)},
	description: ${lit(`${c.what} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${lit([...(c.modes ?? ['client']), ...(server && !c.modes ? ['server'] : [])])},
	async test({ target, assert, flushSync, tick }) {
		const output = target.querySelector('output');
		const next = target.querySelector(':scope > button');
		await tick();
		const elements = [...output.querySelectorAll('*')];
		for (const [i, step] of steps.entries()) {
			if (i > 0) {
				next.click();
				flushSync();
				await tick();
			}
			assert.equal(elements.length, step.elements.length);
			for (const [k, want] of step.elements.entries()) {
				const el = elements[k];
				const at = 'step ' + i + ', element ' + k;
				assert.deepEqual(attributes(el), want.attrs, at);
				for (const [name, value] of Object.entries(want.form ?? {})) assert.equal(el[name], value, name + ', ' + at);
			}
${
			usesEdits
				? `			for (const [k, what, value] of step.edits ?? []) {
				elements[k][what] = value;
			}
`
				: ''
		}		}
	}${
		server
			? `,
	testServer({ html, assert }) {
		const body = html.slice(html.indexOf('<output>') + 8, html.indexOf('</output>')).replace(/<!--.*?-->/gs, '');
		const decode = (s) => s.replaceAll('&lt;', '<').replaceAll('&gt;', '>').replaceAll('&quot;', '"').replaceAll('&amp;', '&');
		const tags = [...body.matchAll(/<[a-zA-Z][^\\s/>]*((?:\\s+[^\\s=>/]+(?:="[^"]*")?)*)\\s*\\/?>/g)];
		assert.deepEqual(tags.map((t) => [...t[1].matchAll(/([^\\s=]+)(?:="([^"]*)")?/g)].map((a) => [a[1], decode(a[2] ?? '')]).filter(([n]) => n !== 'class' && n !== 'style').sort(byName)), server);
	}`
			: ''
	}
});
`
	);
}
if (problems.length) {
	console.error(problems.join('\n'));
	process.exit(1);
}

const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
if (check) {
	const differences = present.filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) differences.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) differences.push(`different: ${f}`);
	}
	if (differences.length) {
		console.error(differences.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${CASES.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${CASES.length} tests written`);
}
