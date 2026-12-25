#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-22-custom-renderers-04 from the Lean
 * model of formal/lean/SvelteElements/Pkg22CustomRenderers04*.lean (Annex D.12): the class, the style and
 * the spread attributes of custom renderer elements, the scoping class, and the wrapper of a component
 * with custom property attributes, also across crossings.
 *
 *   node tools/lean-packages/22-custom-renderers-04.js [--check] [--model <svelte-model>]
 *
 * A test mounts a component of one of two custom renderers or of the DOM and changes its state. After
 * every step it compares with the model, on both sides of every crossing:
 *
 * - the tree, with the renderer that each element was created with, the attributes, and which elements
 *   and crossings are the same nodes as before;
 * - the names of the created elements of each custom renderer;
 * - that each `setAttribute` and `removeAttribute` call of the model was made, and that no value passed to
 *   `setAttribute` is nullish.
 *
 * What Annex E leaves open is not tested: the class is compared as a set of tokens, in which one unknown
 * token, the same for all elements of the component, stands for the scoping class; the style as the values
 * of each property in order; the name of the wrapper in an SVG position is any name, and its
 * `display: contents` is optional. The model runs with both values of a bare attribute in a spread and with
 * both treatments of a dynamic style that has neither directives nor declarations; a template for
 * which the results differ is an error here, and is skipped among the random ones.
 *
 * The templates avoid the reference defects listed in tools/lean-packages/22-custom-renderers-03.js.
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model. `--fuzz <directory> --runs <n>
 * --seed <s>` writes only random templates, with new seeds, to another directory.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '22-custom-renderers-04';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const args = process.argv.slice(2);
const fuzz = args.includes('--fuzz') ? path.resolve(args[args.indexOf('--fuzz') + 1]) : null;
const option = (name, value) => (args.includes(name) ? Number(args[args.indexOf(name) + 1]) : value);
const OUT = fuzz ?? path.join(ROOT, 'tests/suite/90-formal-pkg-' + KEY);
const check = args.includes('--check');
if (args.includes('--model')) process.env.SVELTE_MODEL_BIN = args[args.indexOf('--model') + 1];

// after SVELTE_MODEL_BIN is set: front.js reads it when it is loaded
const { convert } = await import('../lean-check/convert.js');
const { astItem, runAst, BIN } = await import('../lean-syntax/front.js');
const { declarations } = await import('../lean-check/unified.js');

/** @param {any[]} inputs */
function model(inputs) {
	const res = spawnSync(BIN, ['elements-pkg-' + KEY], { cwd: ROOT, input: JSON.stringify(inputs), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	const out = JSON.parse(res.stdout);
	inputs.forEach((x, i) => {
		if (out[i]?.error !== undefined) throw new Error(`model: ${JSON.stringify(out[i].error)} for ${JSON.stringify(x).slice(0, 300)}`);
	});
	return out;
}

/** The abstract syntax of the sources, by the Lean front end. */
async function parse(sources) {
	const items = sources.map((source) => {
		const it = astItem(source, { fragments: convert(source, {}).syntax.fragments });
		return { ...it, declarations: declarations(source, it) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	return asts.map((o, i) => {
		if (!o.ok) throw new Error(`the model rejects: ${sources[i]}`);
		return o.component;
	});
}

/** Whether the compiler parses a source text. */
function accepted(source) {
	try {
		convert(source, {});
		return true;
	} catch {
		return false;
	}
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

/* ------------------------------------------------------------------ values */

const js = (v) => JSON.stringify(v);

/** A component as a value of the state, by its name in `comps`. */
class Comp {
	/** @param {string} name */
	constructor(name) {
		this.name = name;
	}
}

/** A value as the input of the model (`jsonVal` of package 03); a component is a function with its number in the program `names`. */
function toModel(v, names) {
	if (v === undefined) return { $: 'undefined' };
	if (v instanceof Comp) return { $: 'function', n: names.indexOf(v.name) };
	if (Array.isArray(v)) return v.map((x) => toModel(x, names));
	if (v && typeof v === 'object') return { o: Object.entries(v).map(([k, x]) => [k, toModel(x, names)]) };
	return v;
}
const key = (k) => (/^[A-Za-z_][\w]*$/.test(k) ? k : js(k));
/** A value as source text. */
function code(v) {
	if (v === undefined) return 'undefined';
	if (v instanceof Comp) return v.name;
	if (Array.isArray(v)) return `[${v.map(code).join(', ')}]`;
	if (v && typeof v === 'object') return Object.keys(v).length ? `{ ${Object.entries(v).map(([k, x]) => `${key(k)}: ${code(x)}`).join(', ')} }` : '{}';
	return js(v);
}
/** A value of the model as source text. */
function modelCode(v) {
	if (Array.isArray(v)) return `[${v.map(modelCode).join(', ')}]`;
	if (v && typeof v === 'object') {
		if (v.o) return v.o.length ? `{ ${v.o.map(([k, x]) => `${key(k)}: ${modelCode(x)}`).join(', ')} }` : '{}';
		throw new Error(`unexpected value ${js(v)}`);
	}
	return js(v);
}

/* ------------------------------------------------------------------ test files */

/** The name that the model gives the wrapper in an SVG position. */
const SVG = '(svg)';

const HARNESS = `import { mount } from 'svelte';
import { createRenderer } from 'svelte/renderer';

/** The calls since the last check, and the content of the mounted component. */
let calls = [];
let root;

/** A custom renderer. Its crossings are elements named "crossing", with their \`container\` and \`guest\`. */
export function make(id) {
	const create = (name, rest) => ({ type: 'element', id, name, attributes: {}, children: [], parent: null, ...rest });
	const remove = (node) => {
		if (!node.parent) return;
		node.parent.children.splice(node.parent.children.indexOf(node), 1);
		node.parent = null;
	};
	const connect = (host, container, guest) => {
		calls.push({ op: 'cross', id: host === null ? 'dom' : host.id, guest });
		let node;
		if (host === null) node = Object.assign(document.createElement('crossing'), { crossing: true, container, guest });
		else node = host.crossing(container, guest);
		return { node, container, destroy() {} };
	};
	const renderer = {
		id,
		crossing: (container, guest) => create('crossing', { crossing: true, container, guest }),
		createFragment: () => ({ type: 'fragment', id, children: [], parent: null }),
		createElement(name) {
			calls.push({ op: 'el', id, name });
			return create(name);
		},
		createText: (data) => ({ type: 'text', id, data, parent: null }),
		createComment: (data) => ({ type: 'comment', id, data, parent: null }),
		getNodeType: (node) => node.type,
		getText: (node) => node.data,
		setText(node, text) {
			node.data = text;
		},
		getAttribute: (element, name) => element.attributes[name] ?? null,
		setAttribute(element, name, value) {
			calls.push({ op: 'set', id, element, name, value });
			element.attributes[name] = value;
		},
		removeAttribute(element, name) {
			calls.push({ op: 'rem', id, element, name });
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
		embed: ({ host }) => connect(host, renderer.createFragment(), id),
		host: () => connect(renderer, document.createElement('dom-container'), 'dom')
	};
	return createRenderer(renderer);
}

/** Mounts a component into content of \`renderer\` (null for the DOM). */
export function start(Component, renderer) {
	root = renderer ? renderer.createFragment() : document.createElement('div');
	mount(Component, renderer ? { target: root, renderer } : { target: root });
}

/** The declarations of a style, sorted by property: only the order of the values of one property counts. */
const style = (value) =>
	(value ?? '')
		.split(';')
		.map((d) => d.trim())
		.filter(Boolean)
		.map((d) => [d.slice(0, d.indexOf(':')).trim(), d.slice(d.indexOf(':') + 1).trim()])
		.map(([name, v]) => [name.startsWith('--') ? name : name.toLowerCase(), v])
		.sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));

/** The elements and crossings so far by their number in the expected results, and the scoping classes. */
const known = new Map();
const scopes = new Map();

/** The tokens of a class, with the one unknown token named as in the expected result. */
function tokens(assert, actual, wanted) {
	const names = wanted.split(' ').filter(Boolean);
	const scope = names.find((n) => n.startsWith('(scope-'));
	const found = [...new Set(actual.split(/\\s+/).filter(Boolean))];
	const unknown = found.filter((n) => !names.includes(n));
	if (scope && unknown.length === 1) {
		if (!scopes.has(scope)) {
			assert.ok(![...scopes.values()].includes(unknown[0]), 'each component has its own scoping class');
			scopes.set(scope, unknown[0]);
		}
		if (scopes.get(scope) === unknown[0]) found[found.indexOf(unknown[0])] = scope;
	}
	return [found.sort(), [...new Set(names)].sort()];
}

/** Compares the value of an attribute; \`dom\`: an attribute of a DOM element. */
function same(assert, actual, wanted, name, where, dom, svg) {
	if (typeof wanted === 'string' && (name === 'class' || name === 'style')) {
		assert.equal(typeof actual, 'string', where + ' is a String');
		if (name === 'class') assert.deepEqual(...tokens(assert, actual, wanted), where);
		else {
			const mask = (ds) => ds.filter(([k]) => !svg || k !== 'display');
			assert.deepEqual(mask(style(actual)), mask(style(wanted)), where);
			// the wrapper in an HTML position: display: contents comes first
			if (wanted.startsWith('display: contents;') && !svg) assert.match(actual, /^\\s*display\\s*:\\s*contents\\s*(;|$)/, where);
		}
	} else if (dom) assert.equal(actual, String(wanted), where);
	else {
		assert.deepEqual(actual, wanted, where);
		assert.equal(typeof actual, typeof wanted, 'the type of ' + where);
	}
}

/**
 * Compares the content and the calls since the last check with the expected ones.
 * @param {any} assert
 * @param {string | number} mounted the renderer of the root
 * @param {any[]} tree a text is a String, an element \`[number, renderer, name, attributes, children]\`, a
 *   crossing \`{ number, guest, children }\`
 * @param {{ created: any[], crossed: any[], set: any[], removed: any[] }} expected
 */
export function check(assert, mounted, tree, expected) {
	const svg = (name) => name === '${SVG}';
	// adjacent texts are one text, and an empty text is a marker
	const texts = (items) =>
		items.reduce((out, x) => {
			if (typeof x === 'string' && typeof out.at(-1) === 'string') out[out.length - 1] += x;
			else if (x !== '') out.push(x);
			return out;
		}, []);
	const compare = (parent, id, wanted, where) => {
		const dom = id === 'dom';
		const nodes = texts(
			[...(dom ? parent.childNodes : parent.children)]
				.filter((n) => (dom ? n.nodeType !== 8 : n.type !== 'comment'))
				.map((n) => ((dom ? n.nodeType === 3 : n.type === 'text') ? n.data : n))
		);
		wanted = texts(wanted);
		const name = (n) => (typeof n === 'string' ? n : n.crossing ? 'crossing to ' + n.guest : '<' + (dom ? n.nodeName.toLowerCase() : n.name) + '>');
		assert.deepEqual(
			nodes.map(name),
			wanted.map((w, i) => (typeof w === 'string' ? w : Array.isArray(w) ? (svg(w[2]) && nodes[i] && !nodes[i].crossing ? name(nodes[i]) : '<' + (dom ? w[2].toLowerCase() : w[2]) + '>') : 'crossing to ' + w.guest)),
			'the children of ' + where
		);
		wanted.forEach((w, i) => {
			if (typeof w === 'string') return;
			const node = nodes[i];
			const number = Array.isArray(w) ? w[0] : w.number;
			const label = Array.isArray(w) ? w[2] : name(node);
			if (known.has(number)) assert.ok(known.get(number) === node, label + ' is the same node as before');
			else assert.ok(![...known.values()].includes(node), label + ' is a new node');
			known.set(number, node);
			if (!Array.isArray(w)) return compare(node.container, w.guest, w.children, label);
			const [, r, , attributes, children] = w;
			if (!dom) assert.equal(node.id, r, 'the renderer of ' + label);
			const actual = dom ? Object.fromEntries([...node.attributes].map((a) => [a.name, a.value])) : node.attributes;
			if (svg(label) && !attributes.style) delete actual.style;
			assert.deepEqual(Object.keys(actual).sort(), Object.keys(attributes).sort(), 'the attributes of ' + label);
			for (const k in attributes) same(assert, actual[k], attributes[k], k, k + ' of ' + label, dom, svg(label));
			compare(node, id, children, label);
		});
	};
	compare(root, mounted, tree, 'the root');
	const created = calls.filter((c) => c.op === 'el').map((c) => c.id + ' ' + c.name);
	for (const c of expected.created.filter((c) => !c.endsWith('${SVG}'))) {
		assert.ok(created.includes(c), 'createElement: ' + c);
		created.splice(created.indexOf(c), 1);
	}
	assert.equal(created.length, expected.created.filter((c) => c.endsWith('${SVG}')).length, 'no other element is created: ' + created);
	assert.deepEqual(calls.filter((c) => c.op === 'cross').map((c) => c.id + ' ' + c.guest).sort(), expected.crossed, 'the crossings');
	const made = (op, r, number, name) => calls.filter((c) => c.op === op && c.id === r && c.element === known.get(number) && c.name === name);
	for (const [r, number, name, wanted] of expected.set) {
		const last = made('set', r, number, name).at(-1);
		assert.ok(last, 'setAttribute for ' + name);
		same(assert, last.value, wanted, name, 'setAttribute for ' + name);
	}
	for (const [r, number, name] of expected.removed) {
		assert.ok(made('rem', r, number, name).length > 0, 'removeAttribute for ' + name);
	}
	for (const c of calls) if (c.op === 'set') assert.ok(c.value != null, 'setAttribute with a nullish value for ' + c.name);
	calls = [];
}
`;

const VARS = ['v', 'w', 'c', 's', 'o', 't', 'xs'];
/** The variables that have a component as their value; only the tests that use them declare them. */
const DYNAMIC = ['C', 'D'];
const varsOf = (c) => [...VARS, ...DYNAMIC].filter((v) => v in c.steps[0]);
const stateOf = (c) =>
	`class State {\n${[...VARS, ...DYNAMIC.filter((v) => v in c.steps[0])].map((v) => `\t${v} = $state.raw();\n`).join('')}}\nexport const state = new State();\n`;
/** The renderers: two custom renderers, which can cross into each other and into the DOM, and the DOM. */
const RENDERERS = { a: [0, [true, true]], b: [1, [true, true]], dom: null };

const optionsOf = ({ r = 'a', ns }) =>
	r === 'dom' && !ns ? '' : `<svelte:options${r === 'dom' ? '' : ` customRenderer="./${r}.js"`}${ns ? ` namespace="${ns}"` : ''} />\n`;
const styleOf = ({ css }) => (css ? `<style>${css}</style>\n` : '');
const importsOf = (c) =>
	Object.keys(c.comps ?? {})
		.filter((n) => c.template.includes('<' + n))
		.map((n) => `\timport ${n} from './${n}.svelte';\n`)
		.join('');
const scene = (c) => {
	const vars = varsOf(c);
	return `${optionsOf(c)}<script>\n${importsOf(c)}\timport { state } from './state.svelte.js';\n${vars.map((v) => `\tlet ${v} = $derived(state.${v});\n`).join('')}</script>\n${c.template}\n${styleOf(c)}`;
};
const child = (x) => {
	const names = Object.entries(x.props ?? {}).map(([n, d]) => (d === null ? n : `${n} = ${d}`));
	const lines = importsOf(x) + (names.length ? `\tlet { ${names.join(', ')} } = $props();\n` : '');
	return `${optionsOf(x)}${lines ? `<script>\n${lines}</script>\n` : ''}${x.template}\n${styleOf(x)}`;
};
// a component of `comps` can use the others
const childrenOf = (c) => Object.entries(c.comps ?? {}).map(([name, x]) => [name, { ...x, comps: c.comps }]);

/** The expected results of a step as arguments of `check`. */
function expectation(step, previous) {
	const flat = new Map();
	const walk = (nodes) => nodes.forEach((n) => typeof n === 'object' && (n.el && flat.set(n.x, new Map(n.attrs)), walk(n.kids)));
	walk(previous?.tree ?? []);
	const names = new Map();
	const elements = (nodes) => nodes.forEach((n) => typeof n === 'object' && (names.set(n.x, n.el), elements(n.kids)));
	elements(step.tree);
	const of = (op) => step.calls.filter((c) => c[0] === op).map((c) => c.slice(1));
	// the calls on DOM elements are not observed, and an equal value can be set again or not
	const open = (r, x, k) => r === 'dom' || (names.get(x) === SVG && k === 'style');
	const set = of('set').filter(([r, x, k, v]) => !open(r, x, k) && !(flat.get(x)?.has(k) && js(flat.get(x).get(k)) === js(v)));
	const node = (n) =>
		typeof n === 'string'
			? js(n)
			: n.el
				? `[${n.x}, ${js(n.r)}, ${js(n.el)}, ${n.attrs.length ? `{ ${n.attrs.map(([k, v]) => `${key(k)}: ${modelCode(v)}`).join(', ')} }` : '{}'}, [${n.kids.map(node).join(', ')}]]`
				: `{ number: ${n.x}, guest: ${js(n.cross)}, children: [${n.kids.map(node).join(', ')}] }`;
	const rows = (xs) => `[${xs.map((r) => `[${r.map((x) => modelCode(x)).join(', ')}]`).join(', ')}]`;
	const pairs = (op) => of(op).map((r) => r.join(' '));
	return `[${step.tree.map(node).join(', ')}], { created: ${js(pairs('el').filter((c) => !c.startsWith('dom ')))}, crossed: ${js(pairs('cross').sort())}, set: ${rows(set)}, removed: ${rows(of('rem').filter((r) => !open(...r)))} }`;
}

function files(c, steps) {
	const mounted = c.mount ?? c.r ?? 'a';
	const id = RENDERERS[mounted]?.[0] ?? 'dom';
	const checks = steps
		.map((r, i) => `${i ? `		set(${code(c.steps[i])});\n		flushSync();\n` : ''}		check(assert, ${js(id)}, ${expectation(r, steps[i - 1])});\n`)
		.join('');
	const used = Object.keys(RENDERERS).filter((r) => r !== 'dom' && [c, ...Object.values(c.comps ?? {}), { r: mounted }].some((x) => (x.r ?? 'a') === r));
	const values = new Set(c.steps.flatMap((s) => Object.values(s)).filter((v) => v instanceof Comp).map((v) => v.name));
	const out = {
		'renderer.js': HARNESS,
		'state.svelte.js': stateOf(c),
		'Scene.svelte': scene(c),
		'main.svelte.js': `import Scene from './Scene.svelte';\nimport { state } from './state.svelte.js';\nimport { start } from './renderer.js';\n${[...values].map((n) => `import ${n} from './${n}.svelte';\n`).join('')}${mounted === 'dom' ? '' : `import renderer from './${mounted}.js';\n`}\nexport const set = (values) => Object.assign(state, values);\nexport function run() {\n\tset(${code(c.steps[0])});\n\tstart(Scene, ${mounted === 'dom' ? 'null' : 'renderer'});\n}\nexport { check } from './renderer.js';\n${values.size ? `export { ${[...values].join(', ')} };\n` : ''}`,
		'test.js': `import { defineTest } from '#harness';

// Generated by tools/lean-packages/${KEY}.js
export default defineTest({
	spec: [${c.spec.map((s) => `'renderer.${s}'`).join(', ')}],
	description: ${js(c.description)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	test({ module, flushSync, assert }) {
		const { ${['run', 'set', 'check', ...values].join(', ')} } = module;
		run();
		flushSync();
${checks}	}
});
`
	};
	for (const r of used) out[r + '.js'] = `import { make } from './renderer.js';\nexport default make(${RENDERERS[r][0]});\n`;
	for (const [n, x] of childrenOf(c)) out[n + '.svelte'] = child(x);
	return out;
}

/* ------------------------------------------------------------------ cases */

const [CLASS, STYLE, SPREAD, SCOPE] = ['attr.class', 'attr.style', 'attr.spread', 'css.scoping-class'];
const [CP, CP_DOM, CP_WRAP] = ['attr.custom-properties', 'attr.custom-properties-dom-content', 'attr.custom-properties-wrapper'];

const SLOT = { props: { p: null, children: null }, template: '<in-A a={p}>{@render children?.()}</in-A>{p}' };

/** @type {any[]} */
const cases = [
	{
		name: 'class-values',
		spec: [CLASS],
		description: 'The class is one String from the class attribute, arrays and objects included, and is removed when the value is null or undefined and there is no other class',
		template: '<box class={c}></box><box class="a {c}"></box><box class="{c}"></box><box class={["x", c, { y: v }]}></box><box class></box><box class=" p  q "></box><svelte:element this={"dyn"} class={c}></svelte:element>',
		steps: [
			{ c: 'k', v: 1 },
			{ c: undefined, v: 0 },
			{ c: 'k l', v: 0 },
			{ c: null, v: 1 },
			{ c: '', v: 1 },
			{ c: 7, v: 1 },
			{ c: false, v: null }
		]
	},
	{
		name: 'class-directives',
		spec: [CLASS],
		description: 'class: directives are part of the class String: they add their name, or remove it from the class attribute, on elements, with a spread and on svelte:element',
		template: '<box class={c} class:x={v} class:y={w}></box><box class:x={v} class:y={w}></box><box class="x a" class:x={v}></box><box {...o} class:x={v}></box><box class={c} {...o} class:x={w}></box><svelte:element this={"dyn"} class={c} class:x={v}></svelte:element>',
		steps: [
			{ c: undefined, v: 0, w: 0, o: {} },
			{ c: 'x k', v: 0, w: 1, o: { class: 'm x' } },
			{ c: ['y', { k: 1 }], v: 1, w: 0, o: { class: { x: 0, n: 1 } } },
			{ c: null, v: 1, w: 1, o: { class: null } },
			{ c: null, v: 0, w: 0, o: { q: 1 } }
		]
	},
	{
		name: 'scoping-class',
		spec: [SCOPE, CLASS],
		description: 'The scoping class is part of the class of the elements that a selector of the component may match, also without a class attribute, and stays when the class value is nullish; the elements of other components have their own scoping class',
		template: '<box></box><box class="k"></box><other class={c}></other><p-Q class={c} class:m={v}></p-Q><r class:m={v}></r><s1 a={v} class={c}></s1><t1 {...o}></t1><Child /><Plain /><svelte:element this={t} class={c}></svelte:element>',
		css: 'box { x: y } .m { x: y } [a] { x: y } t1.z { x: y }',
		comps: {
			Child: { template: '<box class="k"></box><u2 class="v"></u2><g>x</g>', css: '.v { x: y } g { z: y }' },
			Plain: { template: '<box class="k"></box><g></g>' }
		},
		steps: [
			{ c: 'k', v: 1, t: 'dyn', o: { class: 'z' } },
			{ c: null, v: 0, t: 'dyn', o: {} },
			{ c: undefined, v: 1, t: 'other', o: { class: null, q: 1 } },
			{ c: 'n', v: null, t: null, o: { class: ['w', 'z'] } }
		]
	},
	{
		name: 'scoping-class-structure',
		spec: [SCOPE],
		description: 'Which elements have the scoping class depends on combinators, blocks and snippets as for a DOM component',
		template: '<g><box></box>{#if v}<h2></h2>{:else}<h3></h3>{/if}<sib></sib></g><box></box>{#each xs as x (x)}<li2><box></box></li2>{/each}{#snippet s1(x)}<sn a={x}></sn>{/snippet}<g>{@render s1(v)}</g><sib></sib>',
		css: 'g > box { x: y } h2 + sib { x: y } li2 { x: y } sn { x: y } unused { x: y }',
		steps: [
			{ v: 1, xs: [1, 2] },
			{ v: 0, xs: [2] }
		]
	},
	{
		name: 'scoping-class-crossing',
		spec: [SCOPE, CLASS],
		description: 'A custom renderer component and a DOM component with the same template and style sheet have the scoping class on the same elements, also in content of the other',
		template: '<box class={c}></box><i></i><DomA {c}><b class={c}>{c}</b></DomA>',
		css: 'box { x: y } b { x: y }',
		comps: { DomA: { r: 'dom', props: { c: null, children: null }, template: '<box class={c}></box><i></i>{@render children()}<CusB {c} />', css: 'box { x: y } b { x: z }' }, CusB: { r: 'b', props: { c: null }, template: '<box class={c}></box><i class={c}></i>', css: 'i { x: y }' } },
		steps: [{ c: 'k' }, { c: null }, { c: 'l' }]
	},
	{
		name: 'style-values',
		spec: [STYLE],
		description: 'The style is one String of declarations from the style attribute, set again when it changes and removed when the value is null or undefined',
		template: '<box style={s}></box><box style="--a: {v}; b: {w}"></box><box {...o}></box><svelte:element this={"dyn"} style={s}></svelte:element>',
		steps: [
			{ s: 'color: red', v: 1, w: 'x', o: { style: 'a: b' } },
			{ s: undefined, v: 1, w: 'y', o: { style: null } },
			{ s: ' color : red;;b:c', v: '', w: 'y', o: { style: 'a:c' } },
			{ s: null, v: 0, w: null, o: {} }
		]
	},
	{
		name: 'style-directives',
		spec: [STYLE],
		description: 'style: directives replace the declarations of the same property, with priorities, custom properties and nullish values, and the attribute is removed when nothing is left',
		template: '<box style="Color: red; b: c !important" style:color={v} style:b|important={w} style:--Cc={v}></box><box style:x={v} style:Yy={w}></box><box style={s} style:color={v}></box><box style:v style:p="a{w}b" style:q="lit"></box><box {...o} style:color={v}></box><svelte:element this={"dyn"} style={s} style:x={v}></svelte:element>',
		steps: [
			{ v: 'blue', w: 1, s: 'color: green; --Cc: 1; e: f', o: { style: 'color: a; e: f' } },
			{ v: null, w: 2, s: 'color: green', o: { style: 'e: f' } },
			{ v: undefined, w: null, s: null, o: {} },
			{ v: '', w: '', s: ' ; ', o: { style: null } },
			{ v: 0, w: false, s: 'x: 1; x: 2; y: "a;b" /* c: d; */', o: { style: 'color: z' } }
		]
	},
	{
		name: 'style-only',
		spec: [STYLE, CLASS, SPREAD],
		description: 'Only the style and the class that change are set again, next to other attributes',
		template: '<box a={v} style:x={w} class:y={c} {...o}></box>',
		steps: [
			{ v: 1, w: 1, c: 1, o: { p: 1 } },
			{ v: 2, w: 1, c: 1, o: { p: 1 } },
			{ v: 2, w: 2, c: 1, o: { p: 1 } },
			{ v: 2, w: 2, c: 0, o: { p: 2 } },
			{ v: 2, w: null, c: 0, o: { p: null, z: 0 } }
		]
	},
	{
		name: 'spread-keys',
		spec: [SPREAD],
		description: 'The properties of a spread are attributes with their names and values; a key that begins with $$ or with another case variant of "on" is ignored, also as an attribute of the element, but not "$x" or "On" alone; "on" is an event handler',
		template: '<box {...o}></box><box ONfoo="1" On="2" oNx={v} {...o}></box><svelte:element this={"dyn"} {...o} OnA={v}></svelte:element>',
		steps: [
			{ v: 1, o: { a: 1, $$x: 1, $$: 2, $y: 3, On: 4, ON: 6, Onclick: 7, ONX: 8, oN1: 9, 'a:B': [1], n: 0, f: false, e: '', on: 5 } },
			{ v: 2, o: { a: { k: 1 }, $$x: 2, On: null, on: null, Onclick: null, z: 'z', n: undefined } },
			{ v: 2, o: {} }
		]
	},
	{
		name: 'spread-merge',
		spec: [SPREAD],
		description: 'Attributes and spreads are merged in order: the last one gives the value, an absent or nullish property is removed, and class and style of the merged object are converted',
		template: '<box a="1" {...o} b={v} {...w}></box><box {...o} class="k" {...w} style="s: t"></box><box {...w} {...o}></box>',
		steps: [
			{ v: 1, o: { a: 2, b: 2, c: 2 }, w: { b: 3, class: ['m', { n: 1 }], style: 'u: v' } },
			{ v: 1, o: { c: null }, w: null },
			{ v: null, o: { a: undefined, class: 'q', style: 'x: y' }, w: { c: 5 } },
			{ v: 4, o: null, w: { class: null, style: null } }
		]
	},
	{
		name: 'custom-properties',
		spec: [CP, CP_WRAP],
		description: 'A component with custom property attributes is in one wrapper whose style has the custom properties that are not null, undefined or empty; it is set again when they change, and the wrapper stays the same element',
		template: '<Child --a={v} --B-c="x{w}" p={v}><b>{w}</b></Child><box><Child --z={w}/></box>{#if v}<Child --only="1" />{/if}<Child p="none" />{#each xs as x (x)}<Child --x={x} p={x} />{/each}',
		comps: { Child: SLOT },
		steps: [
			{ v: 'red', w: 1, xs: [1, 2] },
			{ v: null, w: 2, xs: [2, 1, 3] },
			{ v: '', w: null, xs: [3] },
			{ v: 0, w: '', xs: [] },
			{ v: false, w: undefined, xs: [1] }
		]
	},
	{
		name: 'custom-properties-crossing',
		spec: [CP],
		description: 'The wrapper of a component of another renderer, or of the DOM, is an element of the renderer of the enclosing content, and the crossing is inside it',
		template: '<Other --a={v} p={v}><b>{v}</b></Other><Dom --a={v} --b="2" p={w}><Same --c={w} p="s" /></Dom><Same --d={w}><Other --e={v} /></Same>',
		comps: { Same: SLOT, Other: { ...SLOT, r: 'b' }, Dom: { ...SLOT, r: 'dom' } },
		steps: [
			{ v: 'red', w: 1 },
			{ v: 'blue', w: 1 },
			{ v: null, w: 2 }
		]
	},
	{
		name: 'custom-properties-dom',
		spec: [CP_DOM, CP],
		description: 'In DOM content, the wrapper of a custom renderer component is a DOM element as for a DOM component, and the crossing is inside it; a component inside the crossing has a wrapper of its renderer',
		r: 'dom',
		template: '<div><Cus --a={v} --b="1" p={v}><Dom --c={w} p="d" /></Cus></div>{#if w}<Cus --a={w} />{/if}<Dom --a={v} p={w}><Cus --g={v}><Cus --h={v} /></Cus></Dom>',
		comps: { Cus: { props: SLOT.props, template: '<out-A><Two --t={p}>{@render children?.()}</Two></out-A>' }, Two: SLOT, Dom: { ...SLOT, r: 'dom', template: '<p>{p}</p>{@render children?.()}' } },
		steps: [
			{ v: 'red', w: 1 },
			{ v: 'blue', w: 0 },
			{ v: null, w: 2 }
		]
	},
	{
		name: 'custom-properties-mount',
		spec: [CP, CP_DOM, SCOPE],
		description: 'The same for a component of one custom renderer that is mounted in the DOM and in another custom renderer: the wrappers belong to the renderer of their position',
		mount: 'dom',
		r: 'b',
		template: '<box><Dom --a={v}><Same --b={v}>{v}</Same></Dom></box><Same --c={v} p={v} />',
		css: 'box { x: y }',
		comps: { Same: { ...SLOT, r: 'b', css: 'in-A { x: y }' }, Dom: { ...SLOT, r: 'dom', template: '<p>{@render children?.()}</p>', css: 'p { x: z }' } },
		steps: [{ v: 1 }, { v: null }, { v: '2' }]
	},
	{
		name: 'custom-properties-dynamic',
		spec: [CP, CP_WRAP],
		description: 'The wrapper of a dynamic component and of svelte:component stays the same element when the component changes to one of another renderer or to none, and has the custom properties also without a component',
		template: '<svelte:component this={C} --a={v} p={v}><b>{w}</b></svelte:component><box><D --b={w} p={w} /></box><svg><x><svelte:component this={C} --c="1" /></x><D --d={v} /></svg>',
		comps: { Same: SLOT, Other: { ...SLOT, r: 'b' }, Dom: { ...SLOT, r: 'dom' } },
		steps: [
			{ C: new Comp('Same'), D: new Comp('Dom'), v: 1, w: 1 },
			{ C: new Comp('Other'), D: null, v: 1, w: 2 },
			{ C: false, D: new Comp('Same'), v: 2, w: 2 },
			{ C: new Comp('Dom'), D: new Comp('Same'), v: 2, w: null },
			{ C: new Comp('Same'), D: new Comp('Other'), v: null, w: 3 }
		]
	},
	{
		name: 'custom-properties-dom-dynamic',
		spec: [CP_DOM],
		description: 'In DOM content, the wrapper of a dynamic component is a DOM element that stays when the component changes between the DOM and custom renderers, with the crossing inside it',
		r: 'dom',
		template: '<div><svelte:component this={C} --a={v} p={v}><i>{v}</i></svelte:component></div><D --b={v} />',
		comps: { Cus: SLOT, Oth: { ...SLOT, r: 'b' }, Dom: { ...SLOT, r: 'dom', template: '<p>{p}</p>{@render children?.()}' } },
		steps: [
			{ C: new Comp('Cus'), D: new Comp('Dom'), v: 1 },
			{ C: new Comp('Dom'), D: new Comp('Cus'), v: 2 },
			{ C: undefined, D: new Comp('Oth'), v: 2 },
			{ C: new Comp('Oth'), D: undefined, v: null }
		]
	},
	{
		name: 'wrapper-namespace',
		spec: [CP_WRAP, CP],
		description: 'The namespace of the position decides the wrapper: svelte-css-wrapper with display: contents first in HTML and MathML positions, also in an element with another name inside svg and in foreignObject; an unspecified element in SVG positions',
		template: '<svg><Child --a={v} /><g><Child --b={v} /></g><x><Child --c={v} /></x><foreignObject><Child --d={v} /></foreignObject><MathDiv /></svg><math><Child --e={v} /><mrow><Child --f={v} /></mrow></math><path></path><MathDiv /><svg>{#if v}<Child --g={v} />{/if}</svg>',
		comps: { Child: SLOT, MathDiv: { template: '<Child --h="1" /><Child --i="2" />' } },
		steps: [{ v: 1 }, { v: null }, { v: 'x' }]
	},
	{
		name: 'wrapper-namespace-option',
		spec: [CP_WRAP],
		description: 'The namespace option of the component that contains the position decides for its root, and an inferred namespace replaces it',
		template: '<InSvg /><InMath /><InHtml /><svg><InHtml /></svg>',
		comps: {
			Child: SLOT,
			InSvg: { ns: 'svg', template: '<Child --a="1" /><g><Child --b="1" /></g><foreignObject><Child --c="1" /></foreignObject>' },
			InMath: { ns: 'mathml', template: '<Child --d="1" /><mrow><Child --e="1" /></mrow>' },
			InHtml: { ns: 'svg', template: '<Child --f="1" /><div2></div2>' }
		},
		steps: [{ v: 1 }]
	}
];

/* ------------------------------------------------------------------ random templates */

const VALUES_OF = {
	v: [0, 1, '', 'a', null, undefined, false],
	w: ['', 'b', 2, null, 'cD'],
	c: ['k', 'k l', '', null, undefined, ['m', { k: 1 }], { l: 0, m: 1 }],
	s: ['a: b', 'x: 1; y: 2', 'X:3', null, undefined, '--q: r; x : 2 !important'],
	o: [{}, { p: 1 }, { class: 'k m', q: 'x' }, { style: 's: t; x: 5' }, { class: null, style: null, OnX: 1 }, { $$a: 1, p: null, On: 2 }],
	xs: [[], [1], [2, 1], [1, 2, 3]]
};

function randomCase(rng, i) {
	let ids = 0;
	const NAMES = ['box', 'viewBox', 'a-b', 'g', 'svg', 'math'];
	const attributes = (scope) => {
		const items = [];
		if (rng.chance(0.5)) items.push(rng.pick(['class={c}', 'class="k"', 'class="m {c}"', 'class={[c, "l"]}']));
		if (rng.chance(0.3)) items.push(rng.pick(['{...o}', '{...o}', `{...{ class: c }}`]));
		if (rng.chance(0.4)) items.push(rng.pick([`style={s}`, 'style="x: 1"', `style="y: 1; x: k{w}"`]));
		if (rng.chance(0.3)) items.push(`class:m={${rng.pick(scope)}}`);
		if (rng.chance(0.15)) items.push(`class:k={${rng.pick(scope)}}`);
		if (rng.chance(0.3)) items.push(`style:x={${rng.pick(scope)}}`);
		if (rng.chance(0.15)) items.push(`style:--q|important="z{w}"`);
		if (rng.chance(0.2)) items.push(`t={${rng.pick(scope)}}`);
		return items.map((x) => ' ' + x).join('');
	};
	const nodes = (d, scope) => Array.from({ length: rng.int(1, 3) }, () => node(d, scope)).join('');
	const node = (d, scope) => {
		if (d === 0 || rng.chance(0.1)) return rng.pick(['t', `{${rng.pick(scope)}}`, `<leaf${attributes(scope)} />`, `<leaf${attributes(scope)} />`]);
		const id = 'n' + ++ids;
		const inner = () => nodes(d - 1, scope);
		switch (rng.int(0, 9)) {
			case 0:
			case 1:
			case 2:
			case 3: {
				const name = rng.pick(NAMES);
				return `<${name}${attributes(scope)}>${inner()}</${name}>`;
			}
			case 4:
				return `{#if ${rng.pick(scope)}}${inner()}{:else}${inner()}{/if}`;
			case 5:
				return `{#each xs as ${id} (${id})}${nodes(d - 1, [...scope, id])}{/each}`;
			case 6:
				// no component inside: the reference takes the SVG namespace in an element named g of HTML content
				return `<svelte:element this={'dyn'}${attributes(scope)}>${nodes(0, scope)}</svelte:element>`;
			default: {
				const name = rng.pick(['Same', 'Other', 'Dom', 'Same']);
				const props = [`--a={${rng.pick(scope)}}`, `--b="u{w}"`, `--c`, `--a="2"`].filter((x) => x !== '--c' && rng.chance(0.45));
				return `<${name}${rng.chance(0.6) ? ` p={${rng.pick(scope)}}` : ''}${props.map((x) => ' ' + x).join('')}>${inner()}</${name}>`;
			}
		}
	};
	const css = () => rng.pick(['box { x: y } .m { x: y }', '.k { x: y } dyn { x: y }', '[class] { x: y }', 'box leaf { x: y } g > * { x: y }', 'in-A, leaf { z: y } .l.m { x: y }']);
	const state = () => Object.fromEntries(Object.keys(VALUES_OF).map((v) => [v, rng.pick(VALUES_OF[v])]));
	const inside = '<in-A class={p} class:m={p}>{@render children?.()}</in-A>';
	return {
		name: `random-${String(i + 1).padStart(2, '0')}`,
		spec: [CLASS, STYLE, SPREAD, SCOPE, CP, CP_WRAP],
		description: 'A random template with classes, styles, spreads and components of three renderers with custom properties, and changes of its state',
		template: nodes(3, ['v', 'w']) + nodes(3, ['v', 'w']),
		mount: rng.pick(['a', 'a', 'b', 'dom']),
		css: css(),
		comps: {
			Same: { props: SLOT.props, template: inside },
			Other: { r: 'b', props: SLOT.props, template: inside + '<leaf></leaf>', css: '.m { y: z } leaf { x: 2 }' },
			Dom: { r: 'dom', props: SLOT.props, template: '<p>{p}</p>{@render children?.()}', css: 'p { a: b }' }
		},
		steps: [state(), state(), state(), state()]
	};
}

if (fuzz) cases.length = 0;
const written = cases.length;
const RANDOM = fuzz ? option('--runs', 200) : 8;
for (let seed = option('--seed', 40), i = 0; i < 2 * RANDOM; seed++) {
	const c = randomCase(rngOf(seed), i);
	// a small template tests little, and a large one is hard to read
	if (c.template.length < 250 || c.template.length > 900) continue;
	if (!accepted(scene(c))) continue;
	cases.push(c);
	i++;
}

/* ------------------------------------------------------------------ output */

const sources = cases.flatMap((c) => [scene(c), ...childrenOf(c).map(([, x]) => child(x))]);
const asts = await parse(sources);

/** Moves all positions, so that the components of a program have different ones. */
function shift(node, by) {
	if (Array.isArray(node)) return node.map((x) => shift(x, by));
	if (!node || typeof node !== 'object') return node;
	const out = {};
	for (const [k, v] of Object.entries(node)) out[k] = (k === 'start' || k === 'stop') && typeof v === 'number' ? v + by : shift(v, by);
	return out;
}

let next = 0;
const inputs = cases.map((c) => {
	let offset = 0;
	const comps = [['Scene', c], ...childrenOf(c)].map(([name, x]) => {
		const component = shift(asts[next], offset);
		offset += sources[next++].length + 1;
		return { name, props: Object.entries(x.props ?? {}), renderer: RENDERERS[x.r ?? 'a'], namespace: x.ns ?? 'html', component, stop: offset };
	});
	return { comps, mount: RENDERERS[c.mount ?? c.r ?? 'a'], steps: c.steps.map((s) => Object.entries(s).map(([k, v]) => [k, toModel(v, comps.map((x) => x.name))])) };
});
const results = model(
	inputs.flatMap((x) => [
		{ ...x, bareTrue: false, keepStyle: false, svgName: SVG, svgDisplay: false },
		{ ...x, bareTrue: true, keepStyle: true, svgName: SVG, svgDisplay: false }
	])
);

/** @type {Map<string, string>} */
const output = new Map();
let randoms = 0;
cases.forEach((c, i) => {
	const open = js(results[2 * i]) !== js(results[2 * i + 1]);
	if (i < written && open) throw new Error(`${c.name}: the result is implementation-defined`);
	if (i >= written) {
		if (open || randoms === RANDOM) return;
		c.name = `random-${String(++randoms).padStart(2, '0')}`;
	}
	for (const [f, s] of Object.entries(files(c, results[2 * i]))) output.set(`${c.name}/${f}`, s);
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
	console.log(`wrote ${written + randoms} tests to ${path.relative(ROOT, OUT)}`);
}
