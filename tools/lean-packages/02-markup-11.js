#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-11) for the `class` and `style` attributes of
 * regular elements without `class:` and `style:` directives (sec-class-attribute, sec-style-attribute), the work
 * package 02-markup-11, from the Lean model (formal/lean/SvelteRender/Pkg02Markup11*.lean,
 * SvelteSSR/Pkg02Markup11*.lean, Annex D): `svelte-model class-style-attributes` creates the elements, runs the
 * effect for each further step, and gives the exact class attribute and the declarations of the inline style, and
 * the attributes of the server output for the first step.
 *
 * The abstract syntax of Page.svelte is that of the Lean front end. A test goes from step to step with a button of
 * main.svelte.
 *
 * Left out because of a defect of the reference (Annex F): an empty class in the server output for a literal or with a
 * spread attribute (sec-annex-f-class-empty).
 *
 *   node tools/lean-packages/02-markup-11.js [--check]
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
const KEY = '90-formal-pkg-02-markup-11';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

/**
 * `steps`: the props of Page.svelte in each step, as expressions. `mutate`: the props of Page are properties of one
 * state proxy, and a step changes the elements and the properties of `v` in place instead of replacing it.
 * `from`: the props with which the server renders; the client hydrates its output with those of the first step.
 * @typedef {{ name: string, spec: string[], what: string, source: string, steps: Record<string, string>[],
 *   modes?: string[], mutate?: boolean, from?: Record<string, string> }} Case
 */
/** @type {Case[]} */
const CASES = [
	{
		name: 'class-string',
		spec: ['attr.class.string', 'attr.class.update', 'attr.class.svg', 'attr.class.server'],
		what: 'A String class value is the class attribute, unchanged, for every form of the value and in every namespace',
		source: `<p class="a b">1</p>
<p class={v}>2</p>
<p class="{v}">3</p>
<p class="a {v} b{n}">4</p>
<p class={'x' + n}>5</p>
<svg class={v}><g class="s"/><g class="s{n}"/></svg>
<math class="{v}"><mi class={v}>6</mi></math>
<p {...{ class: v }}>7</p>`,
		steps: [{ v: `'  a  b '`, n: '1' }, { v: `'c'`, n: '1' }, { v: `'<"&>'`, n: 'null' }, { v: `'a b a'`, n: 'false' }]
	},
	{
		name: 'class-escape-server',
		spec: ['attr.class.server', 'attr.style.server'],
		what: 'The server escapes a class and a style value, so that the parser reads the same String',
		source: `<p class={v}></p>
<p class="a{v}"></p>
<p {...{ class: [v, 'b'] }}></p>
<p class={{ '<i class="x">': true, '&amp;': 1 }}></p>
<p style={v}></p>
<p style="--x: {v}"></p>`,
		steps: [{ v: `'"><b>&lt;&quot; &'` }],
		modes: ['server']
	},
	{
		name: 'class-static-empty',
		spec: ['attr.class.static-empty', 'attr.class.svg'],
		what: 'class="" gives no class attribute, and class without a value an empty one, on the client and on the server',
		source: `<p class="">1</p>
<p class>2</p>
<p class="" style={v}>3</p>
<svg class=""><g class/></svg>`,
		steps: [{ v: 'null' }, { v: `'color: red'` }]
	},
	{
		name: 'class-static-empty-spread',
		spec: ['attr.class.static-empty'],
		what: 'Next to a spread attribute, class="" gives no class attribute, also when it replaces one, and class without a value has the value true',
		source: `<p class="" {...o}>1</p>
<p {...o} class="">2</p>
<p class {...o}>3</p>
<p {...o} class>4</p>`,
		steps: [{ o: `{ class: 'a' }` }, { o: '{}' }, { o: `{ class: ['b'] }` }, { o: 'null' }],
		modes: ['client']
	},
	{
		name: 'class-nullish',
		spec: ['attr.class.nullish', 'attr.class.update', 'attr.class.svg', 'attr.class.server'],
		what: 'A null class String gives no class attribute at the creation and in the server output, and removes the attribute on update',
		source: `<p class={v}>1</p>
<p class="{v}">2</p>
<p class="{v}{v}">3</p>
<p class={[v]}>4</p>
<p class={{ a: v }}>5</p>
<svg class={v}><g class="{v}"/></svg>
<math class={v}></math>`,
		steps: [
			{ v: 'null' },
			{ v: `'a'` },
			{ v: 'undefined' },
			{ v: `['a']` },
			{ v: `''` },
			{ v: '{ b: 1 }' },
			{ v: '{ b: 0 }' },
			{ v: `'b'` },
			{ v: '[]' }
		]
	},
	{
		name: 'class-nullish-spread',
		spec: ['attr.class.nullish', 'attr.class.update'],
		what: 'A null class String of a spread property gives no class attribute at the creation, and removes the attribute on update',
		source: `<p {...{ class: v }}>1</p>
<p {...o}>2</p>`,
		steps: [
			{ v: 'null', o: '{}' },
			{ v: `'a'`, o: `{ class: 'a' }` },
			{ v: 'undefined', o: '{}' },
			{ v: `['a']`, o: `{ class: { a: 1 } }` },
			{ v: '{ b: 0 }', o: `{ class: null }` },
			{ v: `'b'`, o: `{ class: 'b' }` },
			{ v: `''`, o: `{ class: '' }` }
		],
		modes: ['client']
	},
	{
		name: 'hydrate-other',
		spec: ['attr.class.nullish', 'attr.class.string', 'attr.class.object', 'attr.class.svg', 'attr.style.nullish', 'attr.style.string'],
		what: 'An element that is hydrated from server output with other values has the class and the style of the client, and no attribute for a null value',
		source: `<p class={v}>1</p>
<p class="{v}">2</p>
<p class={[v]}>3</p>
<p class={w}>4</p>
<p class={{ a: v, b: w }}>5</p>
<svg class={v}><g class={w}/></svg>
<p style={s}>6</p>
<p style="{s}">7</p>
<p style={t}>8</p>`,
		from: { v: `'a'`, w: 'null', s: `'color: red; width: 1px'`, t: 'null' },
		steps: [
			{ v: 'null', w: `'b'`, s: 'null', t: `'top: 1px'` },
			{ v: `'c'`, w: `''`, s: `'color: blue'`, t: 'undefined' },
			{ v: `''`, w: '[1]', s: 'undefined', t: `'left: 2px'` }
		],
		modes: ['hydrate']
	},
	{
		name: 'class-object',
		spec: ['attr.class.object', 'attr.class.server'],
		what: 'The class of an object is the keys with truthy values, in property order, separated by single spaces',
		source: `<p class={v}>1</p>
<p class={{ z: a, 'b  c': b, a: !b }}>2</p>
<svg class={v}></svg>
<p {...{ class: v }}>3</p>`,
		steps: [
			{ v: `{ d: 1, c: 0, b: 'x', a: null, 'e f': [], g: '' }`, a: '1', b: 'true' },
			{ v: '{ a: true, b: undefined, c: false }', a: `''`, b: 'false' },
			{ v: '{ x: {}, a: 1, x2: 0 }', a: '[]', b: `'0'` },
			{ v: `{ '': 1, a: 1 }`, a: '1', b: '1' },
			{ v: `{ a: 1, '': 1, b: 1 }`, a: '1', b: '1' },
			{ v: '{}', a: 'null', b: '0' }
		]
	},
	{
		name: 'class-array',
		spec: ['attr.class.array', 'attr.class.server'],
		what: 'The class of an array is its truthy elements, converted recursively, separated by single spaces',
		source: `<p class={v}>1</p>
<p class={['s', v, a && 't', { u: a, w: 1 }]}>2</p>
<p {...{ class: v }}>3</p>`,
		steps: [
			{ v: `['a', 0, 7, null, 'b c', undefined, false, '', -1]`, a: 'true' },
			{ v: `[['a', ['b', [{ c: 1, d: 0 }, 'e']]], [], {}, [0, ['']], 'f']`, a: '0' },
			{ v: `[true, 'a', true]`, a: `'x'` },
			{ v: `[[[]], [false], { x: '' }]`, a: 'null' }
		]
	},
	{
		name: 'class-primitive',
		spec: ['attr.class.falsy-primitive', 'attr.class.server'],
		what: 'A primitive value that is not undefined or null is converted with ToString: false gives false, and 0 gives 0',
		source: `<p class={v}>1</p>
<p class="{v}">2</p>
<p class={0}>3</p>
<p class={false}>4</p>
<svg class={v}></svg>
<p {...{ class: v }}>5</p>`,
		steps: [{ v: 'false' }, { v: '0' }, { v: 'true' }, { v: '-12' }]
	},
	{
		name: 'class-quoted',
		spec: ['attr.class.quoted-expression', 'attr.class.server'],
		what: 'A quoted single expression is not converted with Clsx: arrays and objects give their String',
		source: `<p class="{v}">1</p>
<p class={v}>2</p>
<p class='{v}'>3</p>
<p class="{['a', { b: true }]}">4</p>
<svg class="{v}"></svg>
<p {...{}} class="{v}">5</p>`,
		steps: [
			{ v: `['a', { b: true }]` },
			{ v: '{ a: 1 }' },
			{ v: `['a', null, 0, ['b', 'c']]` },
			{ v: '[]' },
			{ v: `[[], null]` }
		]
	},
	{
		name: 'class-mutate',
		spec: ['attr.class.update', 'attr.class.array', 'attr.class.object'],
		what: 'A change inside a state array or object of the class value recomputes the class',
		source: `<p class={v}>1</p>
<p class={['x', v]}>2</p>`,
		steps: [
			{ v: `['a', { b: 1, c: 0 }, ['d', 0]]` },
			{ v: `['a', { b: 0, c: 1 }, ['d', 0]]` },
			{ v: `['', { b: 0, c: 1 }, ['d', 5]]` },
			{ v: `['', { b: 0, c: 0 }, [0, '']]` },
			{ v: `['z', { b: 1, c: 0 }, [0, '']]` }
		],
		mutate: true,
		modes: ['client', 'hydrate']
	},
	{
		name: 'style-string',
		spec: ['attr.style.string', 'attr.style.update', 'attr.style.server'],
		what: 'The inline style is the String of the value, parsed as declarations, and a new value replaces all of them',
		source: `<p style="color: red; width: 10px">1</p>
<p style={v}>2</p>
<p style="{v}">3</p>
<p style="top: {n}px; {v}">4</p>
<p {...{ style: v }}>5</p>
<svg style={v}></svg>`,
		steps: [
			{ v: `'color: red; width: 10px; --x: 1'`, n: '3' },
			{ v: `'COLOR: blue !important; color: green; bogus: 1; width'`, n: '4' },
			{ v: `'height: 2px; height: 3px;; width: red; --X: a b'`, n: '4' },
			{ v: '{ color: 1 }', n: '5' },
			{ v: 'false', n: '6' },
			{ v: `['color: red', 1]`, n: '7' }
		]
	},
	{
		name: 'style-nullish',
		spec: ['attr.style.nullish', 'attr.style.update', 'attr.style.server'],
		what: 'An undefined or null style gives no style attribute at the creation and in the server output, and removes it on update',
		source: `<p style={v}>1</p>
<p style="{v}">2</p>
<p {...{ style: v }}>3</p>
<svg style={v}></svg>`,
		steps: [
			{ v: 'null' },
			{ v: `'color: red'` },
			{ v: 'undefined' },
			{ v: `'top: 1px; left: 2px'` },
			{ v: 'null' },
			{ v: `''` },
			{ v: 'undefined' }
		]
	},
	{
		name: 'style-empty-server',
		spec: ['attr.style.server'],
		what: 'The server omits a style whose value is the empty String and not known at compile time',
		source: `<p style={v}></p>
<p style="{v}"></p>
<p style="{v}{v}"></p>
<p style={a}></p>`,
		steps: [{ v: `''`, a: '[]' }],
		modes: ['server']
	}
];

/** @param {string} cmd @param {unknown} input */
const model = (cmd, input) =>
	JSON.parse(execFileSync(BIN, [cmd], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 26 }));

/** A JavaScript literal. @param {unknown} v */
const lit = (v) => JSON.stringify(v).replaceAll('<', '\\x3C').replaceAll('/', '\\/');
/** @param {unknown[]} l @param {string} [ind] */
const lines = (l, ind = '') => `[\n${l.map((x) => `${ind}\t${lit(x)}`).join(',\n')}\n${ind}]`;

const HEAD = `// Generated by tools/lean-packages/02-markup-11.js from the Lean model. Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} */
const files = new Map();
/** @type {string[]} */
const problems = [];
const asts = await runAst(CASES.map((c) => astItem(c.source)));
const outs = model(
	'class-style-attributes',
	CASES.map((c, i) => ({ fragment: asts[i].component.fragment, steps: c.steps.map((s) => Object.entries(s)), ...(c.from ? { from: Object.entries(c.from) } : {}) }))
);

for (const [i, c] of CASES.entries()) {
	const out = outs[i];
	if (out.error) {
		problems.push(`${c.name}: ${out.error}`);
		continue;
	}
	if (JSON.stringify(out.hydrated) !== JSON.stringify(out.steps[0])) problems.push(`${c.name}: hydration and creation differ`);
	const modes = c.modes ?? ['client', 'server', 'hydrate'];
	const onClient = modes.some((m) => m !== 'server');
	const onServer = modes.includes('server');
	const names = Object.keys(c.steps[0]);
	const props = [...(c.from ? [c.from] : []), ...c.steps].map((s) => `\t\t{ ${Object.entries(s).map(([n, v]) => `${n}: ${v}`).join(', ')} }`).join(',\n');
	files.set(`${c.name}/Page.svelte`, `<script>\n\tlet { ${names.join(', ')} } = $props();\n</script>\n\n${c.source}\n`);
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
	const props = $state({ v: structuredClone(steps[0].v) });
	/** Give \`to\` the elements and properties of \`from\`, in place. */
	function copy(to, from) {
		for (const k in from) {
			if (typeof from[k] === 'object') copy(to[k], from[k]);
			else to[k] = from[k];
		}
	}
	const step = () => copy(props.v, steps[++i].v);`
			: c.from
				? `let i = $state(0);
	// the server renders the first element of steps, and the client begins with the second one
	$effect.pre(() => {
		i = 1;
	});`
				: 'let i = $state(0);'
	}
</script>

<output>${c.mutate ? '<Page {...props} />' : '<Page {...steps[i]} />'}</output>
<button onclick={${c.mutate ? 'step' : '() => i++'}}>next</button>
`
	);
	// `free`: the output for an empty style is implementation-defined, and then not compared
	const server = out.server.map((/** @type {any} */ e) => ({ class: e.class, ...(e.free && e.style === '' ? {} : { style: e.style }) }));
	const clientPart = `
	async test({ target, assert, flushSync }) {
		const output = target.querySelector('output');
		const next = target.querySelector(':scope > button');
		const elements = [...output.querySelectorAll('*')];
		for (const [i, step] of steps.entries()) {
			if (i > 0) {
				next.click();
				flushSync();
			}
			assert.equal(elements.length, step.length);
			for (const [k, want] of step.entries()) {
				const el = elements[k];
				const at = 'step ' + i + ', element ' + k;
				assert.equal(el.getAttribute('class'), want.class, 'class, ' + at);
				assert.equal(el.hasAttribute('style'), want.style !== null, 'style attribute, ' + at);
				const names = [...new Set(el.style)].sort();
				assert.deepEqual(names.map((n) => [n, el.style.getPropertyValue(n), el.style.getPropertyPriority(n)]), want.style ?? [], 'style, ' + at);
			}
		}
	}`;
	const serverPart = `
	testServer({ html, assert }) {
		const body = html.slice(html.indexOf('<output>') + 8, html.indexOf('</output>')).replace(/<!--.*?-->/gs, '');
		const decode = (s) => s.replaceAll('&lt;', '<').replaceAll('&gt;', '>').replaceAll('&quot;', '"').replaceAll('&amp;', '&');
		const tags = [...body.matchAll(/<[a-zA-Z][^\\s/>]*((?:\\s+[^\\s=>/]+(?:="[^"]*")?)*)\\s*\\/?>/g)].map((t) =>
			Object.fromEntries([...t[1].matchAll(/([^\\s=]+)(?:="([^"]*)")?/g)].map((a) => [a[1], decode(a[2] ?? '')]))
		);
		assert.equal(tags.length, server.length);
		for (const [k, want] of server.entries()) {
			assert.equal(tags[k].class ?? null, want.class, 'class, element ' + k);
			if ('style' in want) assert.equal(tags[k].style ?? null, want.style, 'style, element ' + k);
		}
	}`;
	files.set(
		`${c.name}/test.js`,
		`${HEAD}
${onClient ? `/** For each step and each element of Page.svelte: its class attribute and the declarations of its inline style, null without the attribute (\`svelte-model class-style-attributes\`). */\nconst steps = ${lines(out.steps)};\n` : ''}${onServer ? `/** The attributes of each start tag of the server output. */\nconst server = ${lines(server)};\n` : ''}
export default defineTest({
	spec: ${lit(c.spec)},
	description: ${lit(`${c.what} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${lit(modes)},${[...(onClient ? [clientPart] : []), ...(onServer ? [serverPart] : [])].join(',')}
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
