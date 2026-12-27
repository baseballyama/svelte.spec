#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-17-styling-12 for nested style elements
 * (sec-nested-style-elements) and the stability of the component scope (css.scope.mark-stable) from the Lean
 * models of formal/lean/SvelteStyle/Pkg17Styling12*.lean.
 *
 *   node tools/lean-packages/17-styling-12.js [--check]
 *
 * - Nested style elements (`svelte-model nested-style`): after each step, the contents of the style elements of the
 *   head and of the body of the document, and the color that their rules give to elements of every component and to
 *   an element outside the target; and once the HTML text of the server, without hydration markers. The tests
 *   `constructs` and `boundary` use the lowering of every construct (`All.allProg`), the others that of `lowProg`.
 * - The component scope (`svelte-model class-directives`): after each step, whether each element has the scoping
 *   class, seen by the color of a scoped rule, and its other classes.
 * - What the compiler does not check: `svelte-model check-codes` gives no diagnostics for the content of a nested
 *   style element.
 *
 * Not here, because the reference disagrees with the specification: white space at the start and at the end of a
 * nested style element in client rendering (it is removed; the server test has it), and contents with `</STYLE>`
 * or `</style >`. Style elements in SVG and MathML are in Annex F (sec-annex-f-raw-text-foreign).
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
const NAME = '90-formal-pkg-17-styling-12';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');
const js = (/** @type {any} */ v) => JSON.stringify(v);

/* ------------------------------------------------------------------ cases */

/**
 * `components`: templates by name, `App` first; `props` the names of the props of the others. `steps`: values of the
 * variables of `App` as JavaScript texts; a variable that a step does not name keeps its value. `probes`: names of
 * elements whose color is compared; the colors of the style sheets have the form `name { color: rgb(...); }`.
 * @typedef {{ name: string, spec: string[], description: string, components: Record<string, string>, props?: Record<string, string[]>, steps: Array<Record<string, string>>, probes?: string[], ssr?: boolean }} Nested
 */
/** @type {Nested[]} */
const nested = [
	{
		name: 'as-is',
		spec: ['css.nested-style.as-is', 'css.nested-style.raw-text', 'css.nested-style.server'],
		description: 'Contents with braces, markup, character references and JavaScript syntax are in the document as written, whatever the state is',
		components: {
			App: `<div><style>{x}</style><style>{#if x}a{/if}{@html x}</style></div>
<div><style>b::after { content: "&amp;&lt;<i>\\26 "; }</style>{x}</div>
<div><style>/* \`\${x}\` '" */ i {
	color:	red;


	}
  u { }</style></div>
<div><style><!-- a --> <script></script></b> :global(s) { &:hover {} }</style></div>
<div><style></style><style />{x}</div>`
		},
		steps: [{ x: "'v'" }, { x: "'w'" }]
	},
	{
		name: 'server-white-space',
		spec: ['css.nested-style.server', 'css.nested-style.as-is'],
		description: 'The server output has the content with its white space, at the position of the element',
		components: {
			App: `<svelte:head><style>
	h { }  </style></svelte:head>
<div><p>a</p><style>  p { color: {x}; }

</style><b>b</b></div>
{#if x}<div> <style> </style> </div>{/if}`
		},
		steps: [{ x: 'true' }],
		ssr: true
	},
	{
		name: 'whole-document',
		spec: ['css.nested-style.as-is', 'css.nested-style.lifecycle'],
		description: 'The rules apply to elements of the parent, of siblings and outside the target, also when the component has its own style',
		components: {
			App: `<p>a</p><b>b</b><One {on} /><Two />`,
			One: `<p>one</p><div>{#if on}<style>p { color: rgb(1, 2, 3); } b { color: rgb(4, 5, 6); }</style>{/if}</div>`,
			Two: `<p class="two">two</p><span><b>b</b></span>`
		},
		props: { One: ['on'] },
		steps: [{ on: 'true' }, { on: 'false' }, { on: 'true' }],
		probes: ['p', 'b']
	},
	{
		name: 'if-branches',
		spec: ['css.nested-style.lifecycle'],
		description: 'Of an if block only the style elements of the branch that is rendered apply',
		components: {
			App: `<p>a</p>
{#if x}
	<style>p { color: rgb(1, 1, 1); }</style>
{:else if y}
	<div>{#if z}<style>p { color: rgb(2, 2, 2); }</style>{/if}</div>
{:else}
	<style>p { color: rgb(3, 3, 3); }</style>text
{/if}`
		},
		steps: [{ x: 'false', y: 'false', z: 'false' }, { x: '1' }, { x: "''", y: 'true' }, { z: 'true' }, { y: 'null' }, { x: 'true' }, { x: 'false', y: 'true' }],
		probes: ['p']
	},
	{
		name: 'blocks',
		spec: ['css.nested-style.lifecycle', 'css.nested-style.as-is'],
		description: 'Style elements in each, else, key and await blocks are there once for each rendered block',
		components: {
			App: `{#each xs as x (x)}<p>{x}</p><style>p { color: rgb(1, 1, 1); }</style>{:else}<style>b { color: rgb(2, 2, 2); }</style>{/each}
{#key k}<b>{k}</b>{#if k}<style>b { color: rgb(3, 3, 3); }</style>{/if}{/key}
{#await k then v}{#if v}<div><style>i { color: rgb(4, 4, 4); }</style></div>{/if}{/await}`
		},
		steps: [{ xs: '[]', k: '0' }, { xs: '[1, 2]' }, { k: '1' }, { xs: '[2]' }, { xs: '[]' }, { k: '0' }],
		probes: ['p', 'b', 'i']
	},
	{
		name: 'head',
		spec: ['css.nested-style.server', 'css.nested-style.lifecycle', 'css.nested-style.as-is'],
		description: 'Style elements in svelte:head are in the head while their component and block are rendered',
		components: {
			App: `<p>a</p><em><style>b { color: rgb(1, 1, 1); }</style></em>
{#if on}<Child {deep} />{/if}
<svelte:head><style>p { color: rgb(1, 1, 1); } {on}</style></svelte:head>`,
			Child: `<b>b</b><svelte:head>{#if deep}<style>p { color: rgb(2, 2, 2); }</style>{/if}</svelte:head><i><style>i { color: rgb(4, 4, 4); }</style></i>`
		},
		props: { Child: ['deep'] },
		steps: [{ on: 'true', deep: 'true' }, { deep: 'false' }, { deep: 'true' }, { on: 'false' }, { on: 'true' }],
		probes: ['p', 'b', 'i']
	},
	{
		name: 'constructs',
		spec: ['css.nested-style.as-is', 'css.nested-style.raw-text', 'css.nested-style.lifecycle', 'css.nested-style.server'],
		description: 'Style elements in snippets, component content, svelte:element and boundaries have their content as written, and come and go with their construct',
		components: {
			App: `{#snippet s(v)}<p>{v}</p><style>p { color: rgb(1, 1, 1); } {v} {@render s(v)}</style>{/snippet}
{#if x}{@const y = x}{@render s(y)}<style>i { color: rgb(1, 1, 1); } {y}</style>{/if}{@html x}
<Box {on}><b>b</b><style>b { color: rgb(2, 2, 2); } {on}</style>{#snippet more()}<style>i { color: rgb(2, 2, 2); } &lt;</style>{/snippet}</Box>
<svelte:element this={t}><style>b { color: rgb(3, 3, 3); } {t}</style><i>i</i></svelte:element>`,
			Box: `<div>{#if on}{@render children()}{/if}</div>{#if !on}{@render more()}{/if}`
		},
		props: { Box: ['on', 'children', 'more'] },
		steps: [{ x: "'a'", on: 'true', t: "'em'" }, { on: 'false' }, { t: 'null' }, { x: "''" }, { on: 'true', t: "'u'" }, { x: "'b'" }],
		probes: ['p', 'b', 'i']
	},
	{
		name: 'boundary',
		spec: ['css.nested-style.as-is', 'css.nested-style.lifecycle', 'css.nested-style.server'],
		description: 'The style elements of a boundary are those of its content, and after an error those of its failed snippet',
		components: {
			App: `<p>a</p><b>b</b>
<svelte:boundary><style>p { color: rgb(1, 1, 1); } {o.v}</style><i>{o.v}</i>{#snippet failed()}<style>b { color: rgb(2, 2, 2); } {failed}</style>{/snippet}</svelte:boundary>`
		},
		steps: [{ o: '{ v: 1 }' }, { o: '{ v: 2 }' }, { o: 'null' }],
		probes: ['p', 'b']
	}
];

/**
 * `styled`: the elements that the scoped rule matches. @typedef {{ name: string, spec: string[], description: string, template: string, steps: Array<Record<string, string>>, styled: string[] }} Mark
 */
/** @type {Mark[]} */
const marks = [
	{
		name: 'mark-class-values',
		spec: ['css.scope.mark-stable'],
		description: 'An element keeps the component scope with every kind of class value, on every kind of element',
		template: `<p class={c}></p>
<p class="a {c}"></p>
<p id="i" class={c} title="t"></p>
<svg><g class={c}></g></svg>
<svelte:element this={'p'} class={c}></svelte:element>
<b class={c}></b>`,
		steps: ["'x'", "'y z'", "''", 'null', 'undefined', "['a', { b: true }]", '{ x: false }', "' '", "'x'"].map((c) => ({ c })),
		styled: ['p', 'g']
	},
	{
		name: 'mark-spread',
		spec: ['css.scope.mark-stable'],
		description: 'An element keeps the component scope when a spread attribute adds, changes and removes its class',
		template: `<p {...o}></p>
<p class="a" {...o}></p>
<p {...o} class={c}></p>
<p {...o} class:on={c}></p>
<svelte:element this={'p'} {...o}></svelte:element>`,
		steps: [{ o: '{}', c: "'k'" }, { o: "{ class: 'x' }" }, { c: 'null' }, { o: '{ class: null }' }, { o: "{ class: 'y', title: 't' }" }, { o: '{ title: \'u\' }', c: "'k'" }, { o: "{ class: '' }" }],
		styled: ['p']
	},
	{
		name: 'mark-directives',
		spec: ['css.scope.mark-stable'],
		description: 'An element keeps the component scope when class: directives add and remove their names',
		template: `<p class:a={v}></p>
<p class="a b" class:a={v} class:b={!v}></p>
<p class={c} class:a={v}></p>
<p class="{c}" class:svelte={v} class:svelte-1={!v}></p>
<svelte:element this={'p'} class={c} class:a={v}></svelte:element>`,
		steps: [{ v: 'false', c: "'a'" }, { v: 'true' }, { c: 'null' }, { v: 'false' }, { c: "'a c'" }, { v: 'true' }],
		styled: ['p']
	}
];

/** Contents that the compiler does not check. */
const unchecked = {
	name: 'not-checked',
	spec: ['css.nested-style.as-is', 'css.nested-style.raw-text'],
	description: 'Contents that would be errors or warnings in the style sheet of the component',
	source: `<div>
	<style>p {{{ :global( > .unused[</style>
	<style>.unused { color: red } :global { } a :global(b) c { }</style>
	<style lang="scss">$a: 1; .x { &-y { width: $a } } {#if</style>
</div>
{#if true}<style>& { } @keyframes {</style>{/if}
<svelte:head><style>:global x, y { } {@html</style></svelte:head>
`
};

/* ------------------------------------------------------------------ the model */

/** @param {string} command @param {any[]} xs */
const model = (command, xs) => {
	const out = JSON.parse(execFileSync(BIN, [command], { input: js(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));
	out.forEach((/** @type {any} */ o, /** @type {number} */ i) => {
		if (o.error) throw new Error(`${command}, case ${i}: ${js(o.error)}`);
	});
	return out;
};

/** The abstract syntax of the sources, by the Lean front end. @param {string[]} sources */
async function parse(sources) {
	const items = sources.map((s) => astItem(s, { fragments: convert(s, { runes: true }).syntax.fragments }));
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast'], cwd: ROOT } });
	return asts.map((/** @type {any} */ o, /** @type {number} */ i) => {
		if (!o.ok) throw new Error(`the model rejects: ${sources[i]}`);
		return o.component;
	});
}

/** `ast` as the lowering reads it: the parameters of a snippet block are the text between the parentheses. @param {any} ast @returns {any} */
const lowered = (ast) =>
	JSON.parse(js(ast), (key, value) => (key === 'parameters' && value ? { ...value, text: value.text.replace(/^\((.*)\)$/s, '$1') } : value));

/** The values of all variables in each step. @param {Array<Record<string, string>>} steps */
const full = (steps) => {
	/** @type {Record<string, string>} */
	let all = {};
	return steps.map((s) => (all = { ...all, ...s }));
};

/** The script of a component with a state variable for each name, and `step(k)`. @param {Array<Record<string, string>>} steps @param {string[]} imports */
const script = (steps, imports) =>
	[
		'<script>',
		...imports.map((n) => `\timport ${n} from './${n}.svelte';`),
		...Object.entries(steps[0]).map(([n, v]) => `\tlet ${n} = $state.raw(${v});`),
		'\tconst steps = [',
		steps.map((s, k) => `\t\t() => { ${k ? Object.entries(s).map(([n, v]) => `${n} = ${v};`).join(' ') : ''} }`).join(',\n'),
		'\t];',
		'\texport function step(k) {',
		'\t\tsteps[k]();',
		'\t}',
		'</script>'
	].join('\n');

/* ------------------------------------------------------------------ the files */

/** @type {Map<string, string>} */
const files = new Map();
/** @param {{ name: string, spec: string[], description: string }} c @param {string} command @param {string} body */
const testFile = (c, command, body) =>
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/17-styling-12.js from the Lean model\n// (formal/lean/SvelteStyle, Annex D, \`${command}\`). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n\tspec: ${js(c.spec)},\n` +
			`\tdescription: ${js(`${c.description} (generated from the Lean model)`)},\n${body}\n});\n`
	);

/** The color that the rules `name { color: ... }` of the contents give to the elements `name`: the last one. @param {string[]} sheets @param {string} name */
const colorOf = (sheets, name) => {
	let color = null;
	for (const s of sheets) for (const m of s.matchAll(/([a-z]+) \{ color: (rgb\([^)]*\)); \}/g)) if (m[1] === name) color = m[2];
	return color;
};

{
	const inputs = [];
	for (const c of nested) {
		const names = Object.keys(c.components);
		const asts = await parse(names.map((n) => c.components[n]));
		names.forEach((n) => {
			const head = n === 'App' ? script(c.steps, names.slice(1)) : c.props?.[n] ? `<script>\n\tlet { ${c.props[n].join(', ')} } = $props();\n</script>` : '';
			files.set(`${c.name}/${n === 'App' ? 'main' : n}.svelte`, `${head ? `${head}\n\n` : ''}${c.components[n]}\n`);
		});
		inputs.push({
			main: 'App',
			components: names.map((n, i) => ({ name: n, props: (c.props?.[n] ?? []).map((name) => ({ name })), fragment: lowered(asts[i].fragment) })),
			steps: full(c.steps).map((s) => Object.entries(s))
		});
	}
	const outs = model('nested-style', inputs);
	nested.forEach((c, k) => {
		/** @type {any[]} */
		const steps = outs[k].steps;
		if (steps.some((s) => s.error)) throw new Error(`${c.name}: ${js(steps)}`);
		if (steps[0].serverBody === undefined) throw new Error(`${c.name}: no server output`);
		const server = `testServer({ html, head, assert }) {
		// without hydration markers, which have no white space
		const text = (s) => s.replace(/<!--\\S*?-->/g, '');
		assert.equal(text(html), ${js(steps[0].serverBody)});
		assert.equal(text(head), ${js(steps[0].serverHead)});
	}`;
		if (c.ssr) return testFile(c, 'nested-style', `\tkind: 'ssr',\n\tcompileOptions: { runes: true },\n\t${server}`);
		const probes = c.probes ?? [];
		const rows = steps.map((s) => `\t\t\t${js({ head: s.head, body: s.body, colors: probes.map((p) => colorOf([...s.head, ...s.body], p)) })}`);
		testFile(
			c,
			'nested-style',
			`	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, window, document, instance, flushSync }) {
		// the contents of the style elements, and the color of the elements of each name, one of them outside the target
		const sheets = (root) => [...root.querySelectorAll('style')].map((el) => el.textContent);
		const probes = ${js(probes)};
		const outside = document.createElement('div');
		outside.append(...probes.map((name) => document.createElement(name)));
		document.body.append(outside);
		const colors = probes.map((name) => () => {
			const found = new Set([...target.querySelectorAll(name), ...outside.querySelectorAll(name)].map((el) => window.getComputedStyle(el).color));
			assert.equal(found.size, 1, \`the colors of \${name}\`);
			const [color] = found;
			return /^rgb\\((?!0, 0, 0)/.test(color) ? color : null;
		});
		const steps = [
${rows.join(',\n')}
		];
		try {
			steps.forEach((expected, k) => {
				if (k) {
					instance.step(k);
					flushSync();
				}
				assert.deepEqual({ head: sheets(document.head), body: sheets(target), colors: colors.map((f) => f()) }, expected, \`step \${k}\`);
			});
		} finally {
			outside.remove();
		}
	},
	${server}`
		);
	});
}

{
	const style = (/** @type {Mark} */ c) => `<style>\n${c.styled.map((s) => `\t${s} { color: rgb(1, 2, 3); }`).join('\n')}\n</style>\n`;
	const texts = marks.map((c) => `${script(c.steps, [])}\n\n${c.template}\n\n${style(c)}`);
	const asts = await parse(texts);
	const outs = model('class-directives', marks.map((c, i) => ({ component: asts[i], styled: c.styled, steps: full(c.steps).map((s) => ({ vars: Object.entries(s), stores: [] })) })));
	marks.forEach((c, k) => {
		/** @type {any[][]} */
		const steps = outs[k].steps;
		for (const s of steps) for (const h of s) if (h.scoped !== c.styled.includes(h.tag)) throw new Error(`${c.name}: ${h.tag} loses the scope`);
		const rows = steps.map((s) => `\t\t\t[${s.map((h) => js([h.tag, ...h.classes, ...(h.scoped ? ['(scoped)'] : [])].join(' '))).join(', ')}]`);
		files.set(`${c.name}/main.svelte`, texts[k]);
		testFile(
			c,
			'class-directives',
			`	kind: 'runtime',
	compileOptions: { runes: true, css: 'injected' },
	test({ target, assert, window, instance, flushSync }) {
		const all = () => [...target.querySelectorAll('*')];
		const elements = () => all().map((el) => {
			const scoped = window.getComputedStyle(el).color === 'rgb(1, 2, 3)' && !el.parentElement.matches('p, g');
			const own = [...new Set((el.getAttribute('class') ?? '').split(/[ \\t\\n\\f\\r]+/).filter((c) => c && !/^svelte-[a-z0-9]{3,}$/.test(c)))].sort();
			return [el.localName, ...own, ...(scoped ? ['(scoped)'] : [])].join(' ');
		});
		const steps = [
${rows.join(',\n')}
		];
		// the same elements in every step
		const before = all();
		steps.forEach((expected, k) => {
			if (k) {
				instance.step(k);
				flushSync();
			}
			assert.deepEqual(elements(), expected, \`step \${k}\`);
			assert.ok(all().every((el, i) => el === before[i]));
		});
	}`
		);
	});
}

{
	const [out] = model('check-codes', [convert(unchecked.source, { runes: true })]);
	if (out.diagnostics.length) throw new Error(`${unchecked.name}: ${js(out.diagnostics)}`);
	files.set(`${unchecked.name}/main.svelte`, unchecked.source);
	testFile(unchecked, 'check-codes', `\tkind: 'compile',\n\tcompileOptions: { runes: true },\n\twarnings: []`);
}

const names = [...nested, ...marks, unchecked].map((c) => c.name);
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
