#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-14-element-directives-04) for the inline
 * styles of elements with `style:` directives (spec/14-element-directives/04-style-directive.md)
 * from the Lean models.
 *
 * Runtime tests: a template is mounted in the values of the first step and updated to those of the
 * others. The expected elements and the declarations of their inline styles after each step are what
 * `svelte-model style-directives` computes (formal/lean/SvelteRender/Pkg14ElementDirectives04*.lean:
 * `run`, the function that the theorems are about), and so is, after mounting, whether an element
 * has a `style` attribute. The order of the declarations, the text of the attribute and an empty
 * attribute that remains after an update are implementation-defined (Annex E) and not compared. The
 * abstract syntax of the inputs is what the model constructs from its own parse of the source text
 * (`svelte-model ast`).
 *
 * Static test: the warnings are those of `svelte-model check`.
 *
 *   node tools/lean-packages/14-element-directives-04.js [--check]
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

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-14-element-directives-04';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/**
 * `steps`: the values of the variables of the script in each step, as texts that are expressions of
 * JavaScript and of the tiny language of the model; a variable that a step does not name keeps its
 * value. `stores`: the same for stores. `client`: only client rendering, without hydration.
 * @typedef {{ name: string, spec: string[], description: string, template: string, steps: Array<Record<string, string>>, stores?: Array<Record<string, string>>, legacy?: boolean, client?: boolean }} Run
 */
/** @type {Run[]} */
const runs = [];

runs.push({
	name: 'values',
	spec: ['style.set', 'style.absent', 'style.update', 'style.text-value'],
	description: 'Absent and other values of every type, one after the other',
	template: `<p style:--v={v}></p>
<p style="--v: base; top: 1px" style:--v="{v}"></p>
<p style:--v|important={v} style:left="1px"></p>
<p {...{ style: '--v: base' }} style:--v={v}></p>
<svelte:element this={'p'} style:--v={v}></svelte:element>`,
	steps: ['0', "''", '1', 'null', 'false', 'undefined', 'true', "'a b'", "''", "'0'", 'null', "'null'"].map((v) => ({ v }))
});
// An object whose String is empty is not absent, and the empty value is valid for a custom property. (The
// tests do not change a value to such an object: the reference then removes the property.)
runs.push({
	name: 'empty-object',
	spec: ['style.absent', 'style.set', 'style.precedence', 'style.no-attribute', 'style.update'],
	description: 'An object that is converted to the empty String is not absent, unlike the empty String',
	template: `<p style:--x={v} style:--y={w}></p>
<p style="--x: b; --y: b; top: 1px" style:--x={v} style:--y={w}></p>
<p {...{ style: '--x: b; --y: b' }} style:--x|important="{v}" style:--y={w}></p>
<svelte:element this={'p'} style:--x={v} style:--y={w}></svelte:element>
<p style:--x="{v}{w}"></p>`,
	steps: [{ v: '[]', w: "''" }, { w: "'r'" }, { v: "['q', 1]" }, { v: "''", w: 'null' }]
});
runs.push({
	name: 'properties',
	spec: ['style.set', 'style.absent', 'style.update'],
	description: 'Properties with a grammar: numbers, lengths and colors',
	template: `<p style:opacity={n} style:z-index={n} style:width={w} style:color={c} style:display={d}></p>`,
	steps: [{ n: '0', w: "'0px'", c: "'red'", d: 'null' }, { n: '1', w: "'2px'" }, { n: 'null', c: "''", d: "'none'" }, { w: 'undefined', c: "'blue'" }, { n: '0' }]
});
runs.push({
	name: 'text-value',
	spec: ['style.text-value', 'style.set', 'style.absent'],
	description: 'Text, sequences of text and expressions, a quoted expression and empty values',
	template: `<p style:color="red" style:opacity="0.5" style:top=1px style:--e="" style:--q='&lt;a b' style:--u=a{x}b></p>
<p style="color: blue; --e: 1; --x: 1" style:width="{w}px" style:color|important="{x}" style:--e="" style:--x="{e}{e}"></p>
<p {...{ style: 'color: blue; --e: 1' }} style:height="{w}{w}px" style:color="green" style:--e=""></p>
<svelte:element this={'p'} style:color=red style:--x="a {x} {w}"></svelte:element>`,
	steps: [{ w: '1', x: "'red'", e: 'null' }, { w: '20' }, { x: "'blue'" }, { e: "'z'" }, { e: "''", w: '3' }]
});
runs.push({
	name: 'important',
	spec: ['style.important', 'style.update', 'style.precedence'],
	description: 'Directives with and without the modifier, on a base with and without the priority',
	template: `<p style:color|important={c} style:top={t}></p>
<p style="color: blue; top: 1px !important; left: 3px !important" style:color|important={c} style:top={t}></p>
<p {...{ style: 'color: blue; top: 1px !important' }} style:top={t} style:color|important="{c}"></p>
<svelte:element this={'p'} style:color|important={c} style:top={t}></svelte:element>`,
	steps: [{ c: "'red'", t: "'2px'" }, { c: "'green'" }, { t: "'4px'" }, { c: 'null', t: 'null' }, { c: "'red'", t: "'2px'" }]
});
runs.push({
	name: 'custom-property',
	spec: ['style.custom-property', 'style.precedence', 'style.update'],
	description: 'Custom properties whose names differ only in case, in directives and in the base',
	template: `<p style:--Ab={v} style:--aB|important={w}></p>
<p style="--ab: 1; --AB: 2; --Ab: 3" style:--Ab={v}></p>
<p {...{ style: '--ab: 1; --Ab: 3' }} style:--Ab={v} style:--AB={w}></p>
<svelte:element this={'p'} style="--ab: 1" style:--Ab={v}></svelte:element>`,
	steps: [{ v: "'x'", w: "'Yy'" }, { v: "'z'" }, { v: 'null' }, { w: 'null', v: '1' }]
});
runs.push({
	name: 'name-case',
	spec: ['style.name.case', 'style.precedence', 'style.update'],
	description: 'Names of properties in several cases, in directives and in the base',
	template: `<p style:Background-Color={v} style:TOP|important={w}></p>
<p style="background-color: blue; Top: 1px; LEFT: 3px" style:BACKGROUND-color={v} style:top={w}></p>
<p {...{ style: 'BACKGROUND-COLOR: blue; left: 3px' }} style:Background-Color={v} style:Left={w}></p>
<svelte:element this={'p'} style="Top: 1px" style:toP={w} style:Color="{v}"></svelte:element>`,
	steps: [{ v: "'red'", w: "'2px'" }, { v: "'green'" }, { v: 'null', w: 'null' }, { v: "'red'" }, { w: "'5px'" }]
});
runs.push({
	name: 'precedence-order',
	spec: ['style.precedence', 'style.update'],
	description: 'Directives before, between and after the style attribute that has their properties',
	template: `<p style="color: blue; top: 1px; left: 2px" style:color={x} style:top={y}></p>
<p style:color={x} style="color: blue !important; top: 1px; left: 2px" style:top={y}></p>
<p style:top={y} style:color={x} style={'top: 1px !important; color: blue; left: 2px !important'}></p>
<p style:color={x} {...{ style: 'color: blue !important; left: 2px' }} style:top={y}></p>
<svelte:element this={'p'} style:color={x} style="left: 2px; color: blue; top: 1px" style:top={y}></svelte:element>`,
	steps: [{ x: "'red'", y: 'null' }, { y: "'5px'" }, { x: 'null' }, { x: "'green'", y: 'null' }]
});
runs.push({
	name: 'precedence-declarations',
	spec: ['style.precedence', 'style.update'],
	description: 'Bases with strings, functions, comments, repeated properties and priorities',
	template: `<p style={b} style:color={v}></p>
<p style="{b}; height: 7px" style:--k={v} style:color={v}></p>
<p {...{ style: b }} style:color={v}></p>`,
	steps: [
		{ v: "'red'", b: `'--s: "a;b: c"; color: blue; width: 1px'` },
		{ b: `'color: blue; --f: f(a;b); top: 1px !important; top: 2px; left: 1px; left: 2px'` },
		{ v: 'null' },
		{ b: `'/* color: blue; */ width: 3px; /* ; */ color: blue; --k: 1'` },
		{ b: `'width: 4px; color: blue !important; color: green'`, v: "'green'" },
		{ b: `' ;; width : 5px ;color:blue;'` },
		{ b: "''" },
		{ b: 'null' },
		{ b: "'background-color: red'", v: "'gray'" }
	]
});
runs.push({
	name: 'no-attribute',
	spec: ['style.no-attribute', 'style.absent', 'style.spread', 'style.svelte-element'],
	description: 'No declaration after mounting, for each kind of base and host',
	template: `<p style:color={v}></p>
<p style="" style:color={v}></p>
<p style={null} style:color={v}></p>
<p style={undefined} style:color={v}></p>
<p style={e} style:color={v}></p>
<p style="{e}" style:color|important={v}></p>
<p style="color: blue" style:color={v}></p>
<p style={'COLOR: blue !important;'} style:color={v}></p>
<p style:color=""></p>
<p style:color={v} style:top="{e}"></p>
<p style="left: 1px" style:color={v}></p>
<p {...{}} style:color={v}></p>
<p {...{ style: null }} style:color={v}></p>
<p {...{ style: 'color: blue' }} style:color={v}></p>
<p style="color: blue" {...{ style: undefined }} style:top={v2}></p>
<svelte:element this={'p'} style:color={v}></svelte:element>
<svelte:element this={'p'} style="color: blue" style:color={v}></svelte:element>
<svg style:color={v}><g style="" style:color={v}></g></svg>`,
	steps: [{ v: 'null', v2: 'null', e: "''" }, { v: "'red'", v2: "'1px'" }]
});
for (const legacy of [false, true])
	runs.push({
		name: `update-${legacy ? 'legacy' : 'runes'}`,
		spec: ['style.update', 'style.set', 'style.absent'],
		description: `Changes of one directive, of the style attribute, of both and of neither ${legacy ? 'in legacy mode' : 'in runes mode'}`,
		template: `<p style={b} style:color={x} style:top={y} id={z}></p>
<p style="{b}; left: 9px" style:color|important={x} style:top={y}></p>
<div style:color={x}><p style={b} style:top={y}>{z}</p></div>`,
		steps: [
			{ b: "'width: 1px'", x: "'red'", y: 'null', z: "'0'" },
			{ x: 'null' },
			{ y: "'2px'" },
			{ b: "'color: blue; height: 1px'" },
			{ z: "'1'" },
			{ x: "'green'", y: 'null', b: "'top: 5px; width: 2px'" },
			{ x: "'blue'" },
			{ b: "''" },
			{ b: 'null', x: "''" },
			{ x: "'red'" }
		],
		legacy
	});
for (const legacy of [false, true])
	runs.push({
		name: `spread-${legacy ? 'legacy' : 'runes'}`,
		spec: ['style.spread', 'style.precedence', 'style.update'],
		description: `The style of the merged object, that of the last style in source order, when it changes and goes away ${legacy ? 'in legacy mode' : 'in runes mode'}`,
		template: `<p {...o} style:color={v}></p>
<p style="color: green; left: 1px" {...o} style:color={v}></p>
<p {...o} style="color: green; left: 1px" style:top|important={w}></p>
<p style:top={w} {...o} {...q} style:color={v}></p>
<svg {...o} style:color={v}></svg>
<svelte:element this={'p'} {...o} style:color={v}></svelte:element>`,
		steps: [
			{ v: 'null', w: "'1px'", o: "{ style: 'color: blue; width: 1px' }", q: '{}' },
			{ v: "'red'" },
			{ o: "{ title: 't' }" },
			{ v: 'null', w: 'null' },
			{ o: "{ style: 'top: 3px !important; color: blue', title: 't' }" },
			{ q: "{ style: 'height: 2px; top: 4px' }" },
			{ o: '{ style: null }', v: "'gray'" },
			{ o: '{}', q: '{}', w: "'2px'" }
		],
		legacy
	});
runs.push({
	name: 'svelte-element',
	spec: ['style.svelte-element', 'style.update'],
	description: 'The element of svelte:element when its tag changes, goes away and comes back',
	template: `<svelte:element this={t} style={b} style:color={v} style:top|important="{v2}"><p style:color={v}></p></svelte:element>
<svelte:element this={t} {...{ style: b }} style:color={v}></svelte:element>`,
	steps: [
		{ t: "'p'", v: "'red'", v2: "'1px'", b: "'color: blue; left: 1px'" },
		{ v: 'null' },
		{ t: "'div'" },
		{ t: 'null', v: "'green'" },
		{ t: "'section'", b: "'top: 5px'", v2: 'null' },
		{ v: "'blue'" },
		{ t: "'svg'", v2: "'2px'" }
	]
});
for (const legacy of [false, true])
	runs.push({
		name: `shorthand-${legacy ? 'legacy' : 'runes'}`,
		spec: ['style.shorthand', 'style.set', 'style.important'],
		description: `Shorthand directives for variables and store subscriptions, and the same with their values ${legacy ? 'in legacy mode' : 'in runes mode'}`,
		template: `<p style:color></p>
<p style:color={color}></p>
<p style="color: blue; top: 1px" style:color|important style:Top></p>
<p style="color: blue; top: 1px" style:color|important={color} style:top={Top}></p>
<p style:$live={$live} style:color={$live}></p>
<svelte:element this={'p'} style:color style:Top></svelte:element>`,
		steps: [{ color: "'red'", Top: "'2px'" }, { color: "''" }, { Top: 'null' }, { color: "'green'" }, {}],
		stores: [{ live: "'red'" }, { live: "'blue'" }, { live: 'null' }, {}, { live: "'green'" }],
		legacy
	});
runs.push({
	name: 'shorthand-store',
	spec: ['style.shorthand'],
	description: 'Shorthand directives for a store subscription, whose CSS name is not a property',
	template: `<p style:$live style:color></p>
<p style="color: blue; left: 1px" style:$live|important></p>
<p {...{ style: 'left: 1px' }} style:$live style:color></p>
<svelte:element this={'p'} style:$live style:color></svelte:element>`,
	steps: [{ color: "'red'" }, { color: 'null' }, {}],
	stores: [{ live: "'red'" }, { live: 'null' }, { live: "'blue'" }],
	// the server output of the reference is wrong (style-shorthand-store-server, Annex F)
	client: true
});

/** @type {Array<{ name: string, spec: string[], description: string, script: string, template: string }>} */
const statics = [
	{
		name: 'static-reference',
		spec: ['style.shorthand', 'style.text-value'],
		description: 'Shorthand directives refer to the variables that they name, as their written values and the chunks of a value do',
		script: '\tlet color = "red";\n\tlet top = "1px";\n\tlet left = "1px";\n\tlet width = 1;\n\tfunction f() {\n\t\tcolor = top = left = "";\n\t\twidth = 2;\n\t}\n\tf();',
		template: '<p style:color style:top={top} style:left|important style:width="{width}px"></p>'
	}
];

// ---- the sources ---------------------------------------------------------------------------------
/** The values of all variables in each step. @param {Array<Record<string, string>>} steps */
const full = (steps) => {
	/** @type {Record<string, string>} */
	let now = {};
	return steps.map((s) => (now = { ...now, ...s }));
};

/** @param {Run} r */
function sourceOf(r) {
	const [first] = r.steps;
	const stores = r.stores?.[0] ?? {};
	const lines = [];
	if (r.stores) lines.push("import { writable } from 'svelte/store';");
	for (const [n, v] of Object.entries(first)) lines.push(r.legacy ? `let ${n} = ${v};` : `let ${n} = $state(${v});`);
	for (const [n, v] of Object.entries(stores)) lines.push(`const ${n} = writable(${v});`);
	lines.push('const steps = [', '\t() => {},');
	r.steps.slice(1).forEach((s, k) => {
		const sets = [
			...Object.entries(s).map(([n, v]) => `${n} = ${v};`),
			...Object.entries(r.stores?.[k + 1] ?? {}).map(([n, v]) => `${n}.set(${v});`)
		];
		lines.push(`\t() => { ${sets.join(' ')} }${k + 2 === r.steps.length ? '' : ','}`);
	});
	lines.push('];', 'export function step(k) {', '\tsteps[k]();', '}');
	return `<script>\n${lines.map((l) => (l ? `\t${l}` : l)).join('\n')}\n</script>\n\n${r.template}\n`;
}

/** @param {{ spec: string[], description: string }} c @param {string} from @param {string} body */
const testFile = (c, from, body) =>
	`// Generated by tools/lean-packages/14-element-directives-04.js from the Lean model\n` +
	`// (${from}). Do not edit: regenerate.\n` +
	`import { defineTest } from '#harness';\n\n` +
	`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
	`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n${body}\n});\n`;

/** @param {string} command @param {any[]} xs */
const model = (command, xs) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** @type {Map<string, string>} */
const files = new Map();

{
	const texts = runs.map(sourceOf);
	const parsed = await runAst(texts.map((t, k) => astItem(t, { fragments: convert(t, { runes: !runs[k].legacy }).syntax.fragments })), { command: { cmd: BIN, args: ['ast'], cwd: ROOT } });
	const outs = model(
		'style-directives',
		runs.map((r, k) => {
			if (!parsed[k].ok) throw new Error(`${r.name}: the model rejects the source text: ${JSON.stringify(parsed[k].error)}`);
			const vars = full(r.steps);
			const stores = full(r.stores ?? r.steps.map(() => ({})));
			return { component: parsed[k].component, steps: vars.map((s, i) => ({ vars: Object.entries(s), stores: Object.entries(stores[i]) })) };
		})
	);
	runs.forEach((r, k) => {
		if (outs[k].error) throw new Error(`${r.name}: ${outs[k].error}`);
		/** @type {any[][]} */
		const steps = outs[k].steps;
		const row = (/** @type {any} */ h) => `${h.tag}${h.style.length ? ':' : ''}${h.style.map((/** @type {string[]} */ d) => ` ${d[0]}=${d[1]}${d[2] && ` !${d[2]}`}`).join(';')}`;
		const expected = steps.map((hs) => `\t\t\t[\n${hs.map((h) => `\t\t\t\t${JSON.stringify(row(h))}`).join(',\n')}\n\t\t\t]`).join(',\n');
		files.set(`${r.name}/main.svelte`, texts[k]);
		files.set(
			`${r.name}/test.js`,
			testFile(
				r,
				'formal/lean/SvelteRender, Annex D, `style-directives`',
				`\tkind: 'runtime',${r.client ? `\n\tmodes: ['client'],` : ''}
	compileOptions: ${JSON.stringify({ runes: !r.legacy })},
	test({ target, assert, instance, flushSync }) {
		// the elements, each with the declarations of its inline style sorted by name (CSSOM may
		// give the empty value of a custom property as white space)
		const elements = () => [...target.querySelectorAll('*')].map((el) => {
			const names = Array.from({ length: el.style.length }, (_, i) => el.style.item(i)).sort();
			const row = (n) => ' ' + n + '=' + el.style.getPropertyValue(n).trim() + (el.style.getPropertyPriority(n) && ' !important');
			return el.localName + (names.length ? ':' : '') + names.map(row).join(';');
		});
		const steps = [
${expected}
		];
		assert.deepEqual([...target.querySelectorAll('*')].map((el) => el.hasAttribute('style')), ${JSON.stringify(steps[0].map((h) => h.attribute))});
		steps.forEach((expected, k) => {
			if (k) {
				instance.step(k);
				flushSync();
			}
			assert.deepEqual(elements(), expected, \`step \${k}\`);
		});
	}`
			)
		);
	});
}
{
	const texts = statics.map((c) => `<script>\n${c.script}\n</script>\n\n${c.template}\n`);
	const outs = model('check', texts.map((t) => convert(t, { runes: true })));
	statics.forEach((c, k) => {
		if (outs[k].error) throw new Error(`${c.name}: ${outs[k].error}`);
		const of = (/** @type {string} */ s) => outs[k].diagnostics.filter((/** @type {any} */ d) => d.severity === s).map((/** @type {any} */ d) => d.code).sort();
		const [errors, warnings] = [of('error'), of('warning')];
		if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
		const result = errors.length ? `\tkind: 'compile-error',\n\tcompileOptions: {"runes":true},\n\terror: { code: '${errors[0]}' }` : `\tkind: 'compile-warning',\n\tcompileOptions: {"runes":true},\n\twarnings: ${JSON.stringify(warnings)}`;
		if (!errors.length && !warnings.length) throw new Error(`${c.name}: no diagnostics`);
		files.set(`${c.name}/main.svelte`, texts[k]);
		files.set(`${c.name}/test.js`, testFile(c, 'formal/lean/SvelteStatic, Annex D, `check`', result));
	});
}

// ---- the files ---------------------------------------------------------------------------------
const names = [...runs, ...statics].map((c) => c.name);
if (new Set(names).size !== names.length) throw new Error('two cases have the same name');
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
	console.log(`${NAME}: ${names.length} tests`);
}
