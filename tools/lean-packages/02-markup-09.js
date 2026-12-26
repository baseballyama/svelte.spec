#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-09) for the attributes of regular elements
 * (sec-attribute-value-evaluation, sec-attribute-runtime, sec-applyattribute), the work package 02-markup-09,
 * from the Lean model (formal/lean/SvelteRender/Pkg02Markup09*.lean, SvelteSSR/Pkg02Markup09*.lean, Annex D):
 * `svelte-model render-attributes` gives the content attributes of every element with their namespaces, its
 * value, checkedness and defaults, the properties without a content attribute and the active element for each
 * step, and the attributes of the server output for the first one.
 *
 * The abstract syntax of Page.svelte is that of the Lean front end. A test goes from step to step with a
 * button of main.svelte. The edits of a step (what the user types or checks, a content attribute that a script
 * changes) are done after its comparison, and show what the next update applies again.
 *
 *   node tools/lean-packages/02-markup-09.js [--check]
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
const KEY = '90-formal-pkg-02-markup-09';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

/**
 * `steps`: the props of Page.svelte in each step, as expressions. `edits`: what is done after each step.
 * `server`: false when the server output is not compared. `active`: another element has the focus before Page
 * is created.
 * @typedef {{ name: string, spec: string[], what: string, source: string, steps: Record<string, string>[],
 *   edits?: any[][], modes?: string[], server?: boolean, active?: boolean }} Case
 */
/** @type {Case[]} */
const CASES = [
	{
		name: 'single-expression',
		spec: ['attr.eval.single-expression'],
		what: 'A quoted single expression has the value of the expression as an unquoted one, without conversion to a String',
		source: `<p hidden={v} data-a={v}></p>
<p hidden="{v}" data-a="{v}"></p>
<input type="checkbox" checked={v} disabled='{v}'>
<input type="checkbox" checked="{v}" disabled={v}>
<p data-a="{v} "></p>`,
		steps: [{ v: 'true' }, { v: '0' }, { v: 'null' }, { v: 'false' }, { v: '1' }]
	},
	{
		name: 'concatenation',
		spec: ['attr.eval.concatenation', 'attr.runtime.stringified', 'attr.runtime.case'],
		what: 'Several chunks give the joined text, in which undefined and null are empty',
		source: `<p title="a{v}b{w} &lt;c&gt;" data-a="{v}{w}" data-b='&amp;{v}'></p>
<svg viewBox="{v} {w}"></svg>`,
		steps: [
			{ v: '1', w: 'undefined' },
			{ v: 'null', w: 'undefined' },
			{ v: 'false', w: `'"x"'` },
			{ v: '[1, null, 2]', w: '0' },
			{ v: `''`, w: 'true' }
		],
		modes: ['client', 'hydrate']
	},
	{
		name: 'static',
		spec: ['attr.runtime.static', 'attr.runtime.case'],
		what: 'A static attribute is a content attribute with the decoded text or the empty String, and the properties of the element reflect it',
		source: `<p title="a &amp; b &lt;c>" data-x lang="" DATA-Up="v" data-n=5></p>
<input required="" disabled maxlength="3" value="s">
<progress value="2" max="5"></progress>
<svg viewBox="0 0 1 1"><linearGradient gradientUnits="userSpaceOnUse"></linearGradient></svg>`,
		steps: [{}],
		modes: ['client', 'hydrate']
	},
	{
		name: 'static-name-exact',
		spec: ['attr.runtime.static-name-exact', 'attr.runtime.muted', 'attr.runtime.default-value-plain'],
		what: 'Only the exact spellings of the static special names are applied as properties, and on a select any spelling of defaultValue is',
		source: `<video muted></video>
<video MUTED></video>
<input defaultValue="a">
<input defaultvalue="b">
<input type="checkbox" defaultChecked>
<input type="checkbox" defaultchecked>
<select data-v={v} defaultValue="2"></select>
<select data-v={v} defaultvalue="2"></select>`,
		steps: [{ v: '1' }],
		server: false
	},
	{
		name: 'stringified',
		spec: ['attr.runtime.stringified', 'attr.runtime.update'],
		what: 'A value that is no String is set as its String, and undefined and null remove the attribute',
		source: `<p data-a={v} aria-hidden={v} role={v}></p>
<input maxlength={v}>
<label for={v}>l</label>
<svg><rect width={v} data-b={v}></rect></svg>`,
		steps: [{ v: 'false' }, { v: '0' }, { v: 'null' }, { v: '[1, 2]' }, { v: `''` }, { v: 'undefined' }, { v: 'true' }],
		modes: ['client', 'hydrate']
	},
	{
		name: 'boolean',
		spec: ['attr.runtime.boolean'],
		what: 'A boolean attribute whose value is no text is present exactly if the value is truthy, and the empty text-only value is present',
		source: `<input disabled={v} required={v} readonly={v} multiple={v}>
<button disabled={v} formnovalidate={v}>b</button>
<select disabled={v} required={v} multiple={v}></select>
<form novalidate={v}></form>
<ol reversed={v}></ol>
<video loop={v} controls={v}></video>
<fieldset disabled="{v}"></fieldset>
<input required="">`,
		steps: [{ v: '1' }, { v: '0' }, { v: `'x'` }, { v: `''` }, { v: 'true' }, { v: 'null' }, { v: '[]' }, { v: 'undefined' }]
	},
	{
		name: 'boolean-absent',
		spec: ['attr.runtime.boolean'],
		what: 'A falsy boolean attribute is absent after the creation, the empty String included, and an element without such a property gets no attribute',
		source: `<input disabled={v} required={w} readonly={v}><button disabled={w}>b</button>
<div disabled={v}></div>
<input type="checkbox" indeterminate={w}>`,
		steps: [{ v: '0', w: `''` }, { v: `''`, w: 'false' }, { v: `'a'`, w: '1' }],
		server: false
	},
	{
		name: 'property',
		spec: ['attr.runtime.property'],
		what: 'A value that is no String is assigned to the property of the name, which its attribute reflects',
		source: `<p hidden={v} translate={v} draggable={v}></p>
<p title={w} lang={w}></p>
<a href={w}>a</a>`,
		steps: [
			{ v: 'false', w: '0' },
			{ v: 'true', w: '[1, 2]' },
			{ v: '0', w: 'null' },
			{ v: '1', w: 'false' },
			{ v: 'null', w: '7' }
		]
	},
	{
		name: 'case',
		spec: ['attr.runtime.case'],
		what: 'Attribute names are lowercased on an HTML element, also in foreignObject, and keep their case on SVG and MathML elements',
		source: `<p DATA-Foo={v} Title={v} ARIA-Label="x{v}"></p>
<svg viewBox={v} DATA-Foo={v}><foreignObject requiredExtensions={v}><p DATA-Foo={v} Title={v}></p></foreignObject></svg>
<math><semantics definitionURL={v} Data-X="{v}y"></semantics></math>`,
		steps: [{ v: `'0 0 1 1'` }, { v: `'0 0 2 2'` }, { v: 'null' }, { v: `'c'` }]
	},
	{
		name: 'xlink',
		spec: ['attr.runtime.xlink'],
		what: 'An attribute whose name starts with xlink: is in the XLink namespace',
		source: `<svg><use xlink:href={v} xlink:title="t" href={v}></use><use xlink:href="#a{v}" data-a={v}></use></svg>`,
		steps: [{ v: `'#x'` }, { v: '1' }, { v: `'#z'` }]
	},
	{
		name: 'update',
		spec: ['attr.runtime.update', 'attr.runtime.value-property', 'attr.runtime.checked-property'],
		what: 'An update applies only the attributes whose value is not the same as the previous one',
		source: `<p title={a} data-b={b} lang="{a}-{a}"></p>
<input value={a} data-b={b}>
<input type="checkbox" checked={c} data-b={b}>`,
		steps: [
			{ a: `'1'`, b: '1', c: 'true' },
			{ a: `'1'`, b: '2', c: 'true' },
			{ a: `'2'`, b: '2', c: 'false' },
			{ a: `'2'`, b: '3', c: 'false' }
		],
		edits: [
			[[0, 'attr', 'title', 'edited'], [0, 'attr', 'lang', null], [1, 'value', 'typed'], [2, 'checked', false]],
			[],
			[[0, 'attr', 'title', null], [0, 'attr', 'data-b', 'x'], [1, 'value', 'again'], [2, 'checked', true]],
			[]
		]
	},
	{
		name: 'value-property',
		spec: ['attr.runtime.value-property', 'attr.runtime.static'],
		what: 'The value attribute with an expression is the value property, sanitized by the type, and not a content attribute',
		source: `<input value={v}>
<input type="number" value={v}>
<input type="url" value={v}>
<textarea value={v}></textarea>
<input value="s">
<input value="x{v}">
<input type="hidden" value={v}>
<input type="submit" value="{v}">`,
		steps: [{ v: `'a'` }, { v: '12' }, { v: 'null' }, { v: `' b '` }, { v: 'false' }, { v: 'undefined' }, { v: '0' }],
		edits: [[], [[0, 'value', 'typed'], [3, 'value', 'typed']], [[4, 'value', 'typed']], [[0, 'value', 'more']]],
		server: false
	},
	{
		name: 'value-nullish',
		spec: ['attr.runtime.value-property', 'attr.runtime.nullish-removed'],
		what: 'A nullish value at the creation leaves the default value or the template, and on an update sets the empty String',
		source: `<input value={v} defaultValue="d">
<input defaultValue="d" value={v}>
<input type="number" value={v}>
<progress value={v} max="9"></progress>`,
		steps: [{ v: 'null' }, { v: '3' }, { v: 'undefined' }, { v: '7' }],
		server: false
	},
	{
		name: 'value-progress',
		spec: ['attr.runtime.value-progress'],
		what: 'The value 0 of a progress element is applied at the creation, on update and from a spread attribute, and is in the server output',
		source: `<progress value={v} max="5"></progress>
<progress value="{v}"></progress>
<progress {...{ value: v }}></progress>
<meter value={w}></meter>`,
		steps: [{ v: '0', w: '1' }, { v: '3', w: '0' }, { v: '0', w: '1' }],
		modes: ['client', 'hydrate']
	},
	{
		name: 'checked-property',
		spec: ['attr.runtime.checked-property', 'attr.runtime.static'],
		what: 'The checked attribute with an expression is the checked property and not a content attribute; a static one is',
		source: `<input type="checkbox" checked={v}>
<input type="radio" name="r" checked={v}>
<input type="checkbox" checked>
<input type="checkbox" checked="x{v}">`,
		steps: [{ v: 'true' }, { v: `''` }, { v: `'a'` }, { v: 'null' }],
		edits: [[], [[0, 'checked', true]], [[1, 'checked', false]], []],
		server: false
	},
	{
		name: 'selected',
		spec: ['attr.runtime.selected'],
		what: 'The selected attribute of an option is present exactly if the value is truthy',
		source: `<select multiple><option selected={v}>a</option><option selected="{w}">b</option><option selected>c</option></select>
<select><optgroup label="g"><option SELECTED={w}>d</option></optgroup></select>`,
		steps: [{ v: '1', w: 'false' }, { v: `''`, w: `'x'` }, { v: 'null', w: '0' }, { v: 'true', w: 'true' }]
	},
	{
		name: 'default-value',
		spec: ['attr.runtime.default-value'],
		what: 'defaultValue and defaultChecked next to a static value, a checked attribute or content set the defaults and not the current state',
		source: `<input value="s" defaultValue={v}>
<textarea defaultValue={v}>text</textarea>
<input type="checkbox" checked defaultChecked={c}>
<input defaultValue="{v}!" value="t">`,
		steps: [{ v: `'a'`, c: 'false' }, { v: '2', c: 'true' }, { v: `''`, c: 'false' }],
		edits: [[], [[0, 'value', 'typed'], [1, 'value', 'typed'], [2, 'checked', false]]],
		server: false
	},
	{
		name: 'default-value-plain',
		spec: ['attr.runtime.default-value-plain'],
		what: 'defaultValue and defaultChecked alone are the state of a control until the user changes it',
		source: `<input defaultValue={v}>
<textarea defaultValue={v}></textarea>
<input type="number" defaultValue="{v}">
<input type="checkbox" defaultChecked={c}>
<input defaultValue="x{v}">`,
		steps: [
			{ v: `'a'`, c: '1' },
			{ v: '2', c: '0' },
			{ v: `'b'`, c: 'true' },
			{ v: '4', c: 'false' }
		],
		edits: [[], [[0, 'value', 'typed'], [1, 'value', 'typed'], [3, 'checked', false]], []],
		server: false
	},
	{
		name: 'autofocus',
		spec: ['attr.runtime.autofocus'],
		what: 'The first focusable element with a truthy autofocus attribute has the focus after mounting, and the property is set',
		source: `<input autofocus={no}>
<input autofocus={yes} disabled>
<button autofocus="{no}">b</button>
<textarea AUTOFOCUS={yes}></textarea>
<input autofocus>
<input>`,
		steps: [{ yes: '1', no: `''` }],
		server: false
	},
	{
		name: 'autofocus-other',
		spec: ['attr.runtime.autofocus'],
		what: 'An element that has the focus before the mount keeps it, and a page without a truthy autofocus attribute takes no focus',
		source: `<input autofocus={v}><button autofocus>b</button>`,
		steps: [{ v: 'true' }],
		active: true,
		server: false
	},
	{
		name: 'autofocus-falsy',
		spec: ['attr.runtime.autofocus'],
		what: 'Without a truthy autofocus attribute no element takes the focus',
		source: `<input autofocus={v}><button autofocus="{v}">b</button>`,
		steps: [{ v: '0' }],
		server: false
	},
	{
		name: 'muted',
		spec: ['attr.runtime.muted'],
		what: 'The muted attribute sets the muted property of a media element',
		source: `<video muted={v}></video>
<audio muted="{v}"></audio>
<video muted></video>
<audio MUTED={v}></audio>`,
		steps: [{ v: 'true' }, { v: 'false' }, { v: '1' }, { v: `''` }, { v: `'x'` }, { v: 'null' }],
		server: false
	},
	{
		name: 'event-not-attribute',
		spec: ['attr.runtime.event-not-attribute'],
		what: 'An attribute whose name as written starts with on and whose value is an expression is no attribute of the DOM or of the server output',
		source: `<p on={f} onclick={f} onfoo="{f}" onBar={f} data-a={v}></p>
<svg><g onclick={f} onFoo={f} data-a={v}></g></svg>`,
		steps: [{ f: '() => 1', v: '1' }, { f: '() => 2', v: '2' }],
		modes: ['client', 'hydrate']
	},
	{
		name: 'event-uppercase',
		spec: ['attr.runtime.event-uppercase', 'attr.runtime.property'],
		what: 'An attribute whose name starts with on in another case is applied under its lowercased name: a function is the handler property, and the server writes its text',
		source: `<p ONCLICK={f} data-a={v}></p>
<input OnInput={f} Onfocus={v}>
<p ONFOO={f} ON={v}></p>`,
		steps: [{ f: '() => 1', v: `'a'` }, { f: '() => 2', v: `'b'` }]
	},
	{
		name: 'alias-case',
		spec: ['attr.runtime.alias-case'],
		what: 'A boolean name or a name of the alias table in any case is applied as that attribute, and the server writes its lowercased name',
		source: `<input READONLY={v} Required={v} DISABLED={v}>
<button formNoValidate={v} Disabled="{v}">b</button>
<form noValidate={v}></form>
<img isMap={v} alt="">
<input TYPE="checkbox" CHECKED={v}>
<input DEFAULTVALUE={w}>
<input type="checkbox" DEFAULTCHECKED={v}>
<video LOOP={v} Controls={v}></video>`,
		steps: [{ v: 'true', w: `'a'` }, { v: '0', w: `'b'` }, { v: `'x'`, w: '3' }, { v: 'null', w: `'c'` }]
	}
];

/** @param {string} cmd @param {unknown} input */
const model = (cmd, input) =>
	JSON.parse(execFileSync(BIN, [cmd], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 26 }));

/** A JavaScript literal. @param {unknown} v */
const lit = (v) => JSON.stringify(v).replaceAll('<', '\\x3C').replaceAll('/', '\\/');
/** @param {unknown[]} l @param {string} [ind] */
const lines = (l, ind = '') => `[\n${l.map((x) => `${ind}\t${lit(x)}`).join(',\n')}\n${ind}]`;

const HEAD = `// Generated by tools/lean-packages/02-markup-09.js from the Lean model. Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} */
const files = new Map();
/** @type {string[]} */
const problems = [];
const asts = await runAst(CASES.map((c) => astItem(c.source)));
const outs = model(
	'render-attributes',
	CASES.map((c, i) => ({
		fragment: asts[i].component.fragment,
		steps: c.steps.map((s) => Object.entries(s)),
		edits: c.edits ?? null,
		active: c.active ?? false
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
	let i = $state(${c.active ? -1 : 0});
</script>

<output>${c.active ? '{#if i >= 0}<Page {...steps[i]} />{/if}' : '<Page {...steps[i]} />'}</output>
<button onclick={() => i++}>next</button>
`
	);
	const server = c.server !== false;
	if (server && out.server.includes(null)) {
		problems.push(`${c.name}: the server output is outside the model`);
		continue;
	}
	const usesEdits = c.edits?.some((e) => e.length);
	const usesActive = c.name.startsWith('autofocus');
	const usesProps = out.steps.some((s) => s.elements.some((e) => e.props.length));
	const steps = out.steps.map((s, j) => ({
		elements: s.elements.map((e) => ({
			attrs: e.attrs.map(([x, n, v]) => (x ? [n, v, 'xlink'] : [n, v])),
			...(Object.keys(e.form).length ? { form: e.form } : {}),
			...(e.props.length ? { props: e.props } : {})
		})),
		...(usesActive ? { active: s.active } : {}),
		...(c.edits?.[j]?.length ? { edits: c.edits[j] } : {})
	}));
	files.set(
		`${c.name}/test.js`,
		`${HEAD}
/** For each step and each element of Page.svelte: its attributes, its state as a form control, and its other properties (\`svelte-model render-attributes\`). */
const steps = ${lines(steps)};
${server ? `/** The attributes of each start tag of the server output. */\nconst server = ${lines(out.server)};\n` : ''}
const byName = (a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0);
const attributes = (el) =>
	[...el.attributes]
		.map((a) => (a.namespaceURI === 'http://www.w3.org/1999/xlink' ? [a.name, a.value, 'xlink'] : [a.name, a.value]))
		.sort(byName);

export default defineTest({
	spec: ${lit(c.spec)},
	description: ${lit(`${c.what} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${lit([...(c.modes ?? ['client']), ...(server && !c.modes ? ['server'] : [])])},
	async test({ target, assert, flushSync, tick${usesActive ? ', window' : ''} }) {
		const output = target.querySelector('output');
		const next = target.querySelector(':scope > button');
${c.active ? `		next.focus();\n		next.click();\n		flushSync();\n` : ''}		await tick();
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
${
	usesProps
		? `				for (const [name, [type, text]] of want.props ?? []) {
					assert.equal(typeof el[name], type, name + ', ' + at);
					assert.equal(String(type === 'function' ? el[name]() : el[name]), text, name + ', ' + at);
				}
`
		: ''
}			}
${usesActive ? `			const active = window.document.activeElement;\n			assert.equal(active === window.document.body ? null : elements.includes(active) ? elements.indexOf(active) : 'outside', step.active);\n` : ''}${
			usesEdits
				? `			for (const [k, what, name, value] of step.edits ?? []) {
				if (what !== 'attr') elements[k][what] = name;
				else if (value === null) elements[k].removeAttribute(name);
				else elements[k].setAttribute(name, value);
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
		assert.deepEqual(tags.map((t) => [...t[1].matchAll(/([^\\s=]+)(?:="([^"]*)")?/g)].map((a) => [a[1], decode(a[2] ?? '')]).sort(byName)), server);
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
