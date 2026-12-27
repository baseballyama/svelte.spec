#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-17-styling-11 for component custom properties
 * (sec-component-custom-properties) from the Lean model of formal/lean/SvelteElements/Pkg17Styling11*.lean
 * (`svelte-model css-custom-properties`, which runs the definitions that the theorems are about).
 *
 *   node tools/lean-packages/17-styling-11.js [--check] [--model <svelte-model>]
 *
 * A test renders a component and changes its state. After every step it compares with the model:
 *
 * - the tree in the DOM: the namespaces, names, attributes and children of the elements, the inline style of each
 *   wrapper, and which elements are the same nodes as before;
 * - the computed values of custom properties on every element, and what `var()` gives in the `color` of the elements
 *   with the declaration `color: var(name, fallback)`;
 *
 * and once the parsed HTML of the server output, and the names of the props that components get.
 *
 * What Annex E leaves open is not tested: comments, the scoping classes, and the white space of a `style`
 * attribute in the server output. jsdom has no `style` on MathML elements, so the test of MathML adds one while
 * its component is mounted. A wrapper g outside an svg element is not hydrated: the HTML parser gives it the HTML
 * namespace.
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model. `--fuzz <directory> --runs <n>
 * --seed <s>` writes only random templates, with new seeds, to another directory.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '17-styling-11';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const args = process.argv.slice(2);
const fuzz = args.includes('--fuzz') ? path.resolve(args[args.indexOf('--fuzz') + 1]) : null;
const option = (/** @type {string} */ name, /** @type {number} */ value) => (args.includes(name) ? Number(args[args.indexOf(name) + 1]) : value);
const OUT = fuzz ?? path.join(ROOT, 'tests/suite/90-formal-pkg-' + KEY);
const check = args.includes('--check');
if (args.includes('--model')) process.env.SVELTE_MODEL_BIN = args[args.indexOf('--model') + 1];

// after SVELTE_MODEL_BIN is set: front.js reads it when it is loaded
const { convert } = await import('../lean-check/convert.js');
const { astItem, runAst, BIN } = await import('../lean-syntax/front.js');
const { declarations } = await import('../lean-check/unified.js');

const js = (/** @type {any} */ v) => JSON.stringify(v);

/** @param {any[]} inputs */
function model(inputs) {
	const res = spawnSync(BIN, ['css-custom-properties'], { cwd: ROOT, input: js(inputs), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	const out = JSON.parse(res.stdout);
	inputs.forEach((x, i) => {
		if (out[i]?.error !== undefined) throw new Error(`model: ${js(out[i].error)} for case ${i}`);
	});
	return out;
}

/** The abstract syntax of the sources, by the Lean front end. @param {string[]} sources */
async function parse(sources) {
	const items = sources.map((source) => {
		const it = astItem(source, { fragments: convert(source, {}).syntax.fragments });
		return { ...it, declarations: declarations(source, it) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	return asts.map((/** @type {any} */ o, /** @type {number} */ i) => {
		if (!o.ok) throw new Error(`the model rejects: ${sources[i]}`);
		return o.component;
	});
}

/** mulberry32 @param {number} s */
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
		int: (/** @type {number} */ lo, /** @type {number} */ hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (/** @type {any[]} */ xs) => xs[Math.floor(next() * xs.length)],
		chance: (/** @type {number} */ p) => next() < p
	};
}

/* ------------------------------------------------------------------ values */

/** A component as a value of the state, by its name in `comps`. */
class Comp {
	/** @param {string} name */
	constructor(name) {
		this.name = name;
	}
}

/** A value as the input of the model; a component is a function with its number in the program `names`. @returns {any} */
function toModel(/** @type {any} */ v, /** @type {string[]} */ names) {
	if (v === undefined) return { $: 'undefined' };
	if (v instanceof Comp) return { $: 'function', n: names.indexOf(v.name) };
	if (Array.isArray(v)) return v.map((x) => toModel(x, names));
	return v;
}
/** A value as source text. @returns {string} */
function code(/** @type {any} */ v) {
	if (v === undefined) return 'undefined';
	if (v instanceof Comp) return v.name;
	if (Array.isArray(v)) return `[${v.map(code).join(', ')}]`;
	return js(v);
}

/* ------------------------------------------------------------------ test files */

const CHECK = `// Generated by tools/lean-packages/${KEY}.js. Do not edit: regenerate.

const NAMESPACES = { html: 'http://www.w3.org/1999/xhtml', svg: 'http://www.w3.org/2000/svg', mathml: 'http://www.w3.org/1998/Math/MathML' };

const pairs = (/** @type {string | null} */ style) =>
	(style ?? '')
		.split(';')
		.map((d) => d.trim())
		.filter(Boolean)
		.map((d) => [d.slice(0, d.indexOf(':')).trim(), d.slice(d.indexOf(':') + 1).trim()]);
const sorted = (/** @type {string[][]} */ ds) => ds.map((d) => d.join(': ')).sort();
/** The declarations of an inline style. */
const inline = (/** @type {CSSStyleDeclaration} */ style) => Array.from({ length: style.length }, (_, i) => [style.item(i), style.getPropertyValue(style.item(i)).trim()]);

/** The content of a node: adjacent texts as one text, and no comments. */
function content(/** @type {Node} */ parent) {
	/** @type {any[]} */
	const out = [];
	for (const node of parent.childNodes) {
		if (node.nodeType === 1) out.push(node);
		else if (node.nodeType === 3 && node.data !== '') {
			if (typeof out.at(-1) === 'string') out[out.length - 1] += node.data;
			else out.push(node.data);
		}
	}
	return out;
}
const merged = (/** @type {any[]} */ nodes) =>
	nodes.reduce((out, n) => {
		if (typeof n === 'string' && typeof out.at(-1) === 'string') out[out.length - 1] += n;
		else if (n !== '') out.push(n);
		return out;
	}, []);

/**
 * Checks the content of the target after a step. An expected element is
 * \`[number, namespace, name, attributes, children]\`, a wrapper \`[number, namespace, name, declarations, children]\` with a
 * list of declarations; \`known\` has the elements of the steps before by their numbers.
 */
export function checkTree(/** @type {any} */ assert, /** @type {Element} */ target, /** @type {any[]} */ wanted, /** @type {Map<number, Element>} */ known, /** @type {string} */ step) {
	const compare = (/** @type {Element} */ parent, /** @type {any[]} */ expected, /** @type {string} */ where) => {
		const nodes = content(parent);
		expected = merged(expected);
		assert.deepEqual(
			nodes.map((n) => (typeof n === 'string' ? n : [n.namespaceURI, n.localName])),
			expected.map((w) => (typeof w === 'string' ? w : [NAMESPACES[w[1]], w[2]])),
			step + ': the children of ' + where
		);
		expected.forEach((w, i) => {
			if (typeof w === 'string') return;
			const [number, , name, attributes, children] = w;
			const el = nodes[i];
			const label = step + ': ' + name + ' in ' + where;
			if (known.has(number)) assert.ok(known.get(number) === el, label + ' is the same element as before');
			else assert.ok(![...known.values()].includes(el), label + ' is a new element');
			known.set(number, el);
			if (Array.isArray(attributes)) {
				assert.deepEqual(sorted(inline(el.style)), sorted(attributes), label + ': inline style');
				assert.deepEqual([...el.attributes].map((a) => a.name).filter((n) => n !== 'style'), [], label + ' has no other attribute');
			} else {
				const actual = Object.fromEntries([...el.attributes].filter((a) => a.name !== 'class').map((a) => [a.name, a.value]));
				assert.deepEqual(sorted(pairs(actual.style)), sorted(pairs(attributes.style)), label + ': style');
				assert.deepEqual({ ...actual, style: '' }, { ...attributes, style: '' }, label + ': attributes');
			}
			compare(el, children, name);
		});
	};
	compare(target, wanted, 'the target');
}

/**
 * Checks the computed values of a custom property, in document order, and the elements whose color uses it: the value of
 * \`var()\` is compared with the color of an element with this value itself.
 */
export function checkComputed(/** @type {any} */ assert, /** @type {Window & typeof globalThis} */ window, /** @type {Element} */ target, /** @type {string} */ name, /** @type {any[]} */ wanted, /** @type {string} */ step) {
	const elements = [...target.querySelectorAll('*')];
	assert.deepEqual(
		elements.map((el) => [el.localName, window.getComputedStyle(el).getPropertyValue(name).trim()]),
		wanted.map(([element, value]) => [element, value ?? '']),
		step + ': computed ' + name
	);
	const color = (/** @type {string} */ value) => {
		const probe = window.document.body.appendChild(window.document.createElement('i'));
		probe.style.color = value;
		const result = window.getComputedStyle(probe).color;
		probe.remove();
		return result;
	};
	elements.forEach((el, i) => {
		if (el.getAttribute('style')?.includes('color: var(' + name + ',')) assert.equal(window.getComputedStyle(el).color, color(wanted[i][2]), step + ': color of ' + el.localName + ' ' + i);
	});
}

/** The parsed server output without what is implementation-defined. */
export function serverTree(/** @type {string} */ html) {
	const template = document.createElement('template');
	template.innerHTML = html;
	const tree = (/** @type {Node} */ parent) =>
		content(parent).map((n) =>
			typeof n === 'string'
				? n
				: [n.namespaceURI, n.localName, [...n.attributes].filter((a) => a.name !== 'class').map((a) => [a.name, a.name === 'style' ? pairs(a.value) : a.value]), /** @type {any} */ (tree(n))]
		);
	return tree(template.content);
}
`;

const MATH = `// Generated by tools/lean-packages/${KEY}.js. Do not edit: regenerate.

/** An effect that gives MathML elements, on which jsdom has no \`style\`, one that is their \`style\` attribute. */
export function mathStyle() {
	const styles = new WeakMap();
	Object.defineProperty(Element.prototype, 'style', {
		configurable: true,
		get() {
			if (!styles.has(this)) {
				const style = document.createElement('i').style;
				style.cssText = this.getAttribute('style') ?? '';
				styles.set(this, style);
			}
			return styles.get(this);
		}
	});
	// @ts-expect-error it is only there during the test
	return () => delete Element.prototype.style;
}
`;

const varsOf = (/** @type {any} */ c) => Object.keys(c.steps[0]);
const optionsOf = (/** @type {any} */ { ns }) => (ns ? `<svelte:options namespace="${ns}" />\n` : '');
/** The components of the program that a source uses, and those that are values of the state. */
const importsOf = (/** @type {any} */ c, /** @type {string[]} */ names) =>
	names
		.filter((n) => c.template.includes('<' + n) || c.steps?.some((/** @type {any} */ s) => Object.values(s).some((v) => v instanceof Comp && v.name === n)))
		.map((n) => `\timport ${n} from './${n}.svelte';\n`)
		.join('');
const compsOf = (/** @type {any} */ c) => Object.entries(c.comps ?? {});
const scene = (/** @type {any} */ c) => {
	const names = compsOf(c).map(([n]) => n);
	const vars = varsOf(c);
	const steps = c.steps.map((/** @type {any} */ s, /** @type {number} */ i) => `\t\t() => {${i ? ' ' + vars.map((v) => `${v} = ${code(s[v])};`).join(' ') + ' ' : ''}}`).join(',\n');
	return `${optionsOf(c)}<script>\n${importsOf(c, names)}${c.math ? "\timport { mathStyle } from './math.js';\n" : ''}${vars.map((v) => `\tlet ${v} = $state.raw(${code(c.steps[0][v])});\n`).join('')}${c.math ? '\t$effect.pre(mathStyle);\n' : ''}\tconst steps = [\n${steps}\n\t];\n\texport function step(k) {\n\t\tsteps[k]();\n\t}\n</script>\n${c.template}\n`;
};
const child = (/** @type {any} */ x, /** @type {string[]} */ names) => {
	const props = Object.entries(x.props ?? {}).map(([n, d]) => (d === null ? n : `${n} = ${d}`));
	const lines = importsOf(x, names) + (x.log ? `\tconst props = $props();\n\tconsole.log(Object.keys(props).join());\n` : props.length ? `\tlet { ${props.join(', ')} } = $props();\n` : '');
	return `${optionsOf(x)}${lines ? `<script>\n${lines}</script>\n` : ''}${x.template}\n`;
};
const sourcesOf = (/** @type {any} */ c) => [scene(c), ...compsOf(c).map(([, x]) => child(x, compsOf(c).map(([n]) => n)))];

/** A node of the model as an argument of \`checkTree\`. @returns {any} */
const node = (/** @type {any} */ n) => (typeof n === 'string' ? n : [n.x, n.ns, n.el, n.style ?? Object.fromEntries(n.attrs), n.kids.map(node)]);

function files(/** @type {any} */ c, /** @type {any} */ r) {
	// the HTML parser puts the wrapper g in the HTML namespace when it is not in an svg element
	const outside = (/** @type {any[]} */ nodes) => nodes.some((n) => typeof n !== 'string' && n.el !== 'svg' && (n.el === 'g' || outside(n.kids)));
	const modes = c.modes ?? (r.steps.some((/** @type {any} */ s) => outside(s.tree)) ? ['client', 'server'] : ['client', 'server', 'hydrate']);
	const client = modes.includes('client');
	const watch = c.watch ?? [];
	const steps = r.steps.map((/** @type {any} */ s) => `\t[\n${s.tree.map((/** @type {any} */ n) => `\t\t${js(node(n))}`).join(',\n')}\n\t]`);
	const computed = r.steps.map((/** @type {any} */ s) => `\t[\n${s.computed.map((/** @type {any} */ l) => `\t\t${js(l)}`).join(',\n')}\n\t]`);
	const test = `
	test({ target, instance, flushSync, assert${watch.length ? ', window' : ''}${c.logs ? ', logs' : ''} }) {
		const known = new Map();
		steps.forEach((tree, k) => {
			if (k) {
				instance.step(k);
				flushSync();
			}
			checkTree(assert, target, tree, known, \`step \${k}\`);
${watch.length ? `			watch.forEach((name, i) => checkComputed(assert, window, target, name, computed[k][i], \`step \${k}\`));\n` : ''}		});
${c.logs ? `		assert.deepEqual(logs, props);\n` : ''}	},
`;
	const imports = [...(client ? ['checkTree'] : []), ...(client && watch.length ? ['checkComputed'] : []), 'serverTree'];
	/** @type {Record<string, string>} */
	const out = {
		'main.svelte': scene(c),
		'test.js': `// Generated by tools/lean-packages/${KEY}.js from the Lean model (Annex D,
// \`css-custom-properties\`). Do not edit: regenerate.
import { defineTest } from '#harness';
import { ${imports.join(', ')} } from '../_lib/check.js';

const html = ${js(r.html)};
${client ? `const steps = [\n${steps.join(',\n')}\n];\n` : ''}${client && watch.length ? `const watch = ${js(watch.map((/** @type {any} */ w) => w[0]))};\nconst computed = [\n${computed.join(',\n')}\n];\n` : ''}${c.logs ? `const props = ${js(r.props.map((/** @type {string[]} */ p) => p.join()))};\n` : ''}
export default defineTest({
	spec: [${c.spec.map((/** @type {string} */ s) => `'css.custom-property.${s}'`).join(', ')}],
	description: ${js(c.description)},
	kind: '${client ? 'runtime' : 'ssr'}',${client && modes.length < 3 ? `\n	modes: ${js(modes)},` : ''}
	compileOptions: { runes: true },${client ? test : ''}
	testServer({ html: actual, assert${c.logs ? ', logs' : ''} }) {
		assert.deepEqual(serverTree(actual), serverTree(html));
${c.logs ? '		assert.deepEqual(logs, props);\n' : ''}	}
});
`
	};
	if (c.math) out['math.js'] = MATH;
	for (const [n, x] of compsOf(c)) out[n + '.svelte'] = child(x, compsOf(c).map(([m]) => m));
	return out;
}

/* ------------------------------------------------------------------ cases */

const [NOT_PROP, WRAPPER, SVG, MATHML, INHERIT, DYNAMIC, SWITCH, NULLISH, SERVER] = ['not-prop', 'wrapper', 'svg', 'mathml', 'inherit', 'dynamic', 'dynamic-component', 'nullish', 'server'];

const BOX = { props: { p: null, children: null }, template: '<p title={p}>{p}</p>{@render children?.()}' };
const MARK = { template: '<b style="color: var(--c, blue)">m</b>' };

/** @type {any[]} */
const cases = [
	{
		name: 'wrapper',
		spec: [WRAPPER, DYNAMIC, NULLISH, SERVER],
		description: 'A component with custom property attributes is in one svelte-css-wrapper element, also in elements, blocks and the content of another component, and one without has none; the inline style follows the values',
		template: 't<Box --a={v} --B-c="x{w}" --lit="1px 2px" p={v}><i>{w}</i></Box><Box p={w} /><div><Box --z={w}><Box --y={v} /></Box></div>{#if v}<Box --only="1" />{/if}<Box --bare --empty="" />{#each xs as x (x)}<Box --x={x} />{/each}{#snippet s(q)}<Box --q={q} />{/snippet}{@render s(w)}',
		comps: { Box: BOX },
		steps: [
			{ v: 'red', w: 1, xs: [1, 2] },
			{ v: null, w: 2, xs: [2, 1, 3] },
			{ v: '', w: null, xs: [3] },
			{ v: 0, w: '', xs: [] },
			{ v: false, w: undefined, xs: [1] },
			{ v: 'a, b', w: undefined, xs: [1] }
		]
	},
	{
		name: 'svg',
		spec: [SVG, WRAPPER, DYNAMIC, SERVER],
		description: 'In SVG content the wrapper is a g element without display, also in an a element and in a component with the namespace option svg; in foreignObject it is svelte-css-wrapper',
		template: '<svg><Dot --a={v} /><g><Dot --b="1" />{#if w}<Dot --c={w} />{/if}</g><a><Dot --d={v} /></a><foreignObject><Box --e={v} p="e" /></foreignObject><Marks /><Dot /></svg><Box --f={v} p="f" />',
		comps: { Dot: { ns: 'svg', template: '<circle r="1"></circle>' }, Box: BOX, Marks: { ns: 'svg', template: '<Dot --g="1" /><Dot />' } },
		steps: [
			{ v: 1, w: 1 },
			{ v: null, w: 2 },
			{ v: 2, w: 0 }
		]
	},
	{
		name: 'svg-root',
		spec: [SVG, WRAPPER, SERVER],
		description: 'A component at the top level next to SVG elements only is in an SVG position, and next to an HTML element it is not (no hydrate mode: the HTML parser puts a g element outside svg in the HTML namespace)',
		template: '<svg><Dot --a="1" /></svg><Dot --b={v} /><Mixed />',
		comps: { Dot: { ns: 'svg', template: '<circle r="1"></circle>' }, Mixed: { template: '<svg></svg><Dot --c="1" /><div></div>' } },
		steps: [{ v: 1 }, { v: null }]
	},
	{
		name: 'mathml',
		spec: [MATHML, DYNAMIC, SERVER],
		description: 'In MathML content, also in blocks, the wrapper is a svelte-css-wrapper element in the MathML namespace with display: contents',
		math: true,
		template: '<math><Num --a={v} /><mrow><Num --b="1" --c={v} />{#if v}<Num --f={v} />{:else}<Num --g="2" />{/if}{#each xs as x (x)}<Num --h={x} />{/each}</mrow><Option /></math><div><Num2 --d={v} /></div>',
		comps: { Num: { ns: 'mathml', template: '<mn>1</mn>' }, Num2: { template: '<p>2</p>' }, Option: { ns: 'mathml', template: '<Num --e="1" /><Num />' } },
		steps: [{ v: 1, xs: [1, 2] }, { v: null, xs: [2, 1] }, { v: 'x', xs: [] }]
	},
	{
		name: 'dynamic-component',
		spec: [SWITCH, DYNAMIC, WRAPPER, INHERIT, SERVER],
		description: 'The wrapper of a dynamic component and of svelte:component is the same element when the component changes, also to none and back, with the new component inside, which inherits the custom properties',
		template: '<div><D --c={v} p={v}><Mark /></D></div><svelte:component this={C} --c={w} p="s" /><svg><E --c="1" /></svg>',
		comps: { A: BOX, B: { props: { p: null, children: null }, template: '<b style="color: var(--c, blue)">{p}</b><i>{@render children?.()}</i>' }, Mark: MARK, Dot: { ns: 'svg', template: '<circle r="1"></circle>' } },
		watch: [['--c', 'blue']],
		steps: [
			{ C: new Comp('A'), D: new Comp('A'), E: new Comp('Dot'), v: 'red', w: 'lime' },
			{ C: new Comp('B'), D: new Comp('B'), E: null, v: 'red', w: 'lime' },
			{ C: undefined, D: null, E: new Comp('Dot'), v: 'green', w: null },
			{ C: new Comp('A'), D: new Comp('B'), E: new Comp('Dot'), v: 'green', w: 'red' }
		]
	},
	{
		name: 'svelte-self',
		spec: [WRAPPER, INHERIT, DYNAMIC, SERVER],
		description: 'svelte:self with custom property attributes has a wrapper for each instance, and an inner value replaces an outer one',
		template: '<Tree depth={2} v={v} --c={w} /><Tree depth={0} v={v} />',
		comps: { Tree: { props: { depth: null, v: null }, template: '<b style="color: var(--c, blue)">{depth}</b>{#if depth}<svelte:self depth={depth === 2 ? 1 : 0} v={v} --c={depth === 2 ? v : null} --d={depth} />{/if}' } },
		watch: [['--c', 'blue'], ['--d', 'blue']],
		steps: [
			{ v: 'red', w: 'lime' },
			{ v: null, w: 'lime' },
			{ v: 'green', w: null }
		]
	},
	{
		name: 'inherit',
		spec: [INHERIT, NULLISH, DYNAMIC],
		description: 'The content of a component inherits the custom properties, also through elements and components without them; a value on an inner element or wrapper replaces it, and a null value does not',
		template: '<Mark /><Box --c={v}><Mark /><Box p="x"><u style="--c: green"><Mark /></u></Box><Box --c={w} --e="1"><Mark /></Box></Box><div style:--c={w}><Mark /><Box --e={v}><Mark /></Box></div>',
		comps: { Box: { props: BOX.props, template: '<section><b style="color: var(--c, blue)">{p}</b>{@render children?.()}</section>' }, Mark: MARK },
		watch: [['--c', 'blue'], ['--e', 'blue']],
		steps: [
			{ v: 'red', w: 'lime' },
			{ v: 'red', w: null },
			{ v: '', w: 'lime' },
			{ v: 'navy', w: undefined }
		]
	},
	{
		name: 'not-prop',
		spec: [NOT_PROP, SERVER],
		description: 'The names of the props of a component are those of its attributes without the custom property attributes',
		template: '<Log --a={v} b={v} -c="1" --0="2" -d-="3" e /><Log --a="1" --b={v} /><Log /><Log a--b="1" --B="x{v}" />',
		comps: { Log: { log: true, template: '<p></p>' } },
		logs: true,
		steps: [{ v: 1 }]
	},
	{
		name: 'escape',
		spec: [SERVER],
		description: 'In the server output the values are escaped: none ends the attribute or the tag, and the declarations are in the order of the attributes (server only: the values are no CSS values, which the DOM would ignore)',
		template: `<Box --z={v} --a={w} --m='"&amp;<' --n={u} --t="x{v}y" /><svg><Dot --k={v} --j={w} /></svg><Box --none={u} /><svg><Dot --none={u} /></svg>`,
		comps: { Box: BOX, Dot: { ns: 'svg', template: '<circle r="1"></circle>' } },
		modes: ['server'],
		steps: [{ v: '"><script>', w: '&quot;\' onload="x"', u: null }]
	}
];

/* ------------------------------------------------------------------ random templates */

function randomCase(/** @type {ReturnType<typeof rngOf>} */ rng) {
	let ids = 0;
	const customs = (/** @type {string[]} */ scope) => ['--c', '--d', '--e'].filter(() => rng.chance(0.4)).map((n) => ` ${n}=${rng.pick(['"red"', '"1{w}"', ...scope.map((v) => `{${v}}`)])}`).join('');
	/** @returns {string} */
	const nodes = (/** @type {number} */ d, /** @type {string[]} */ scope, /** @type {string} */ ns) => Array.from({ length: rng.int(1, 3) }, () => one(d, scope, ns)).join('');
	const one = (/** @type {number} */ d, /** @type {string[]} */ scope, /** @type {string} */ ns) => {
		const leaf = ns === 'svg' ? `<Dot${customs(scope)} />` : `<Mark${customs(scope)} />`;
		if (d === 0) return leaf;
		const id = 'n' + ++ids;
		switch (rng.int(0, 7)) {
			case 0:
				return leaf;
			case 1:
				return `{#if ${rng.pick(scope)}}${nodes(d - 1, scope, ns)}{:else}${nodes(0, scope, ns)}{/if}`;
			case 2:
				return `{#each xs as ${id} (${id})}${nodes(d - 1, [...scope, id], ns)}{/each}`;
			case 3:
				return ns === 'svg' ? `<g>${nodes(d - 1, scope, ns)}</g>` : `<div${rng.chance(0.5) ? ` style:--c={${rng.pick(scope)}}` : ''}>${nodes(d - 1, scope, ns)}</div>`;
			case 4:
				return ns === 'svg' ? `<foreignObject>${nodes(d - 1, scope, 'html')}</foreignObject>` : `<svg>${nodes(d - 1, scope, 'svg')}</svg>`;
			case 5:
				return `<${ns === 'svg' ? 'E' : 'D'}${customs(scope)} />`;
			default:
				return ns === 'svg' ? `<Group${customs(scope)}>${nodes(d - 1, scope, ns)}</Group>` : `<Box${customs(scope)} p={${rng.pick(scope)}}>${nodes(d - 1, scope, ns)}</Box>`;
		}
	};
	const values = ['red', 'lime', null, undefined, '', 0, 'navy', false];
	const state = () => ({ v: rng.pick(values), w: rng.pick(values), xs: rng.pick([[], ['red'], ['lime', 'navy'], ['navy', 'red', 'lime']]), D: rng.pick([new Comp('Mark'), new Comp('Other'), null]), E: rng.pick([new Comp('Dot'), undefined]) });
	return {
		name: 'random',
		spec: [WRAPPER, SVG, INHERIT, DYNAMIC, SWITCH, NULLISH, SERVER],
		description: 'A random template of components with custom properties in HTML and SVG, with blocks, dynamic components and changes of its state',
		template: nodes(3, ['v', 'w'], 'html') + `<div>${nodes(3, ['v', 'w'], 'html')}</div>`,
		comps: {
			Box: BOX,
			Mark: MARK,
			Other: { template: '<Mark --d="green" /><i></i>' },
			Dot: { ns: 'svg', template: '<circle r="1"></circle>' },
			Group: { ns: 'svg', props: { children: null }, template: '<g>{@render children()}</g><Dot --e="1" />' }
		},
		watch: [['--c', 'blue'], ['--d', 'blue']],
		steps: [state(), state(), state(), state()]
	};
}

if (fuzz) cases.length = 0;
const RANDOM = fuzz ? option('--runs', 200) : 5;
for (let seed = option('--seed', 11), i = 0; i < RANDOM; seed++) {
	const c = randomCase(rngOf(seed));
	// a small template tests little, and a large one is hard to read
	if (c.template.length < 200 || c.template.length > 700) continue;
	c.name = `random-${String(++i).padStart(2, '0')}`;
	cases.push(c);
}

/* ------------------------------------------------------------------ output */

const asts = await parse(cases.flatMap(sourcesOf));

/** Moves all positions, so that the components of a program have different ones. @returns {any} */
function shift(/** @type {any} */ x, /** @type {number} */ by) {
	if (Array.isArray(x)) return x.map((y) => shift(y, by));
	if (!x || typeof x !== 'object') return x;
	/** @type {any} */
	const out = {};
	for (const [k, v] of Object.entries(x)) out[k] = (k === 'start' || k === 'stop') && typeof v === 'number' ? v + by : shift(v, by);
	return out;
}

let next = 0;
const inputs = cases.map((c) => {
	let offset = 0;
	const sources = sourcesOf(c);
	/** @type {[string, any][]} */
	const all = [['Main', c], ...compsOf(c)];
	const comps = all.map(([name, x], i) => {
		const component = shift(asts[next++], offset);
		offset += sources[i].length + 1;
		return { name, props: Object.entries(x.props ?? {}), namespace: x.ns ?? 'html', component, stop: offset };
	});
	return { comps, watch: c.watch ?? [], steps: c.steps.map((/** @type {any} */ s) => Object.entries(s).map(([k, v]) => [k, toModel(v, comps.map((x) => x.name))])) };
});
const results = model(inputs);

/** @type {Map<string, string>} */
const output = new Map([['_lib/check.js', CHECK]]);
cases.forEach((c, i) => {
	for (const [f, s] of Object.entries(files(c, results[i]))) output.set(`${c.name}/${f}`, s);
});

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
	console.log(`wrote ${cases.length} tests to ${path.relative(ROOT, OUT)}`);
}
