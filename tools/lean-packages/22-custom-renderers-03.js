#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-22-custom-renderers-03 from the Lean
 * model of formal/lean/SvelteElements/Pkg22CustomRenderers03*.lean (Annex D.12): the nodes that a
 * custom renderer component creates, the attributes of its elements, and `svelte:element`.
 *
 *   node tools/lean-packages/22-custom-renderers-03.js [--check] [--model <svelte-model>]
 *
 * Each test mounts a component and changes its state. After every step it compares with the model:
 *
 * - the tree, with the values of the attributes, the comments of the markup and which elements are
 *   the same objects as before; other comments are markers and are ignored;
 * - the names of the created elements and the data of the created comments of the markup;
 * - that each `setAttribute` and `removeAttribute` call of the model was made, that no value passed to
 *   `setAttribute` is nullish, and that no other attribute changed.
 *
 * What Annex E leaves open is not tested: the order of the calls, the data of the markers, a call for
 * an initial nullish value, and a repeated call with an equal value. The model runs with both values
 * of an attribute without a value; where the results differ, the test accepts both (`BARE`).
 *
 * The templates avoid the reference defects that have a test in tests/suite/22-custom-renderers:
 * `noscript`, functions in spreads and on `svelte:element`, `value`, `checked`, `selected` and
 * `defaultChecked` written directly, and `defaultValue` and `defaultChecked` in a spread. They also
 * avoid fragments that consist of one comment and component elements that contain only comments, which
 * Annex E leaves open for preserved comments, and an each block whose else clause is empty.
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model. `--fuzz <directory> --runs <n>
 * --seed <s>` writes only random templates, with new seeds, to another directory.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '22-custom-renderers-03';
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

/** Whether the compiler parses a source text. */
function accepted(source) {
	try {
		convert(source, {});
		return true;
	} catch {
		return false;
	}
}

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
/**
 * A value of the module values.js, which exports them as `fn`: two functions and two objects. The model
 * knows only which one it is, and the tests check that the renderer gets the same function or object.
 */
class Fn {
	constructor(n) {
		this.n = n;
	}
}
const F0 = new Fn(0);
const F1 = new Fn(1);
const O0 = new Fn(2);
const O1 = new Fn(3);

/** A value as the input of the model (`jsonVal`). */
function toModel(v) {
	if (v === undefined) return { $: 'undefined' };
	if (v instanceof Fn) return { $: 'function', n: v.n };
	if (Array.isArray(v)) return v.map(toModel);
	if (v && typeof v === 'object') return { o: Object.entries(v).map(([k, x]) => [k, toModel(x)]) };
	return v;
}
const key = (k) => (/^[A-Za-z_$][\w$]*$/.test(k) ? k : js(k));
/** A value as source text. */
function code(v) {
	if (v === undefined) return 'undefined';
	if (v instanceof Fn) return `fn[${v.n}]`;
	if (Array.isArray(v)) return `[${v.map(code).join(', ')}]`;
	if (v && typeof v === 'object') return Object.keys(v).length ? `{ ${Object.entries(v).map(([k, x]) => `${key(k)}: ${code(x)}`).join(', ')} }` : '{}';
	return js(v);
}
/** A value of the model as source text. */
function modelCode(v) {
	if (v === BARE) return js(BARE);
	if (Array.isArray(v)) return `[${v.map(modelCode).join(', ')}]`;
	if (v && typeof v === 'object') {
		if (v.$ === 'function') return `fn[${v.n}]`;
		if (v.o) return v.o.length ? `{ ${v.o.map(([k, x]) => `${key(k)}: ${modelCode(x)}`).join(', ')} }` : '{}';
		throw new Error(`unexpected value ${js(v)}`);
	}
	return js(v);
}

/** The value of an attribute without a value: the empty String or true. */
const BARE = '(bare)';
/** The common result of the two runs of the model. */
function merge(a, b) {
	if (js(a) === js(b)) return a;
	if (a === '' && b === true) return BARE;
	if (Array.isArray(a) && Array.isArray(b) && a.length === b.length) return a.map((x, i) => merge(x, b[i]));
	if (a && b && typeof a === 'object' && typeof b === 'object') return Object.fromEntries(Object.keys(a).map((k) => [k, merge(a[k], b[k])]));
	throw new Error(`the runs differ: ${js(a)} ${js(b)}`);
}

/* ------------------------------------------------------------------ test files */

const RENDERER = `import { createRenderer } from 'svelte/renderer';
import { fn } from './values.js';

/** The calls since the last \`check\`, and the container of the component. */
let calls = [];
let root;

const remove = (node) => {
	if (!node.parent) return;
	node.parent.children.splice(node.parent.children.indexOf(node), 1);
	node.parent = null;
};

const renderer = {
	createFragment: () => ({ type: 'fragment', children: [], parent: null }),
	createElement(name) {
		calls.push({ op: 'element', name });
		return { type: 'element', name, attributes: {}, children: [], parent: null };
	},
	createText: (data) => ({ type: 'text', data, parent: null }),
	createComment(data) {
		calls.push({ op: 'comment', name: data });
		return { type: 'comment', data, parent: null };
	},
	getNodeType: (node) => node.type,
	getText: (node) => node.data,
	setText(node, text) {
		node.data = text;
	},
	getAttribute: (element, name) => element.attributes[name] ?? null,
	setAttribute(element, name, value) {
		calls.push({ op: 'set', element, name, value });
		element.attributes[name] = value;
	},
	removeAttribute(element, name) {
		calls.push({ op: 'remove', element, name });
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
		root = renderer.createFragment();
		return { node: document.createElement('crossing-point'), container: root, destroy() {} };
	}
};
export default createRenderer(renderer);

/** The comments of the markup have data that starts with "note"; the other comments are markers. */
const isMarker = (data) => !data.startsWith('note');

/**
 * Compares the content and the calls since the last check with the expected ones.
 * @param {any} assert
 * @param {Map<number, any>} elements the elements so far, by their number in the expected results
 * @param {any[]} tree a text is a String, a comment \`{ comment }\`, an element \`[number, name, attributes, children]\`
 * @param {{ created: string[], comments: string[], set: any[], removed: any[] }} expected
 */
export function check(assert, elements, tree, expected) {
	const known = new Set(elements.values());
	// an attribute without a value is '' or true
	const value = (actual, wanted) => (wanted === '${BARE}' && (actual === '' || actual === true) ? wanted : actual);
	// a function or an object of values.js is passed as it is, not copied or wrapped
	const same = (actual, wanted, name) => assert.ok(!fn.includes(wanted) || actual === wanted, name + ' is the same object');
	const values = (actual, wanted) => Object.fromEntries(Object.entries(actual).map(([k, v]) => [k, value(v, wanted[k])]));
	const compare = (nodes, wanted, where) => {
		nodes = nodes.filter((node) => node.type !== 'comment' || !isMarker(node.data));
		const shape = (node) => (node.type === 'text' ? node.data : node.type === 'comment' ? { comment: node.data } : '<' + node.name + '>');
		assert.deepEqual(nodes.map(shape), wanted.map((w) => (Array.isArray(w) ? '<' + w[1] + '>' : w)), 'the children of ' + where);
		wanted.forEach((w, i) => {
			if (!Array.isArray(w)) return;
			const [number, name, attributes, children] = w;
			if (elements.has(number)) assert.ok(elements.get(number) === nodes[i], name + ' is the same element as before');
			else assert.ok(!known.has(nodes[i]), name + ' is a new element');
			elements.set(number, nodes[i]);
			assert.deepEqual(values(nodes[i].attributes, attributes), attributes, 'the attributes of ' + name);
			// deepEqual compares functions and Strings; a number is not equal to its String
			for (const key in attributes) {
				if (attributes[key] !== '${BARE}') assert.equal(typeof nodes[i].attributes[key], typeof attributes[key]);
				same(nodes[i].attributes[key], attributes[key], key);
			}
			compare(nodes[i].children, children, name);
		});
	};
	compare(root.children, tree, 'the root');
	const names = (op) => calls.filter((call) => call.op === op).map((call) => call.name).sort();
	assert.deepEqual(names('element'), expected.created, 'the created elements');
	assert.deepEqual(names('comment').filter((data) => !isMarker(data)), expected.comments, 'the created comments');
	const made = (op, number, name) => calls.filter((call) => call.op === op && call.element === elements.get(number) && call.name === name);
	for (const [number, name, wanted] of expected.set) {
		const actual = made('set', number, name).at(-1)?.value;
		assert.deepEqual(value(actual, wanted), wanted, 'setAttribute for ' + name);
		assert.ok(wanted === '${BARE}' || typeof actual === typeof wanted, 'the type of ' + name);
		same(actual, wanted, name);
	}
	for (const [number, name] of expected.removed) {
		assert.ok(made('remove', number, name).length > 0, 'removeAttribute for ' + name);
		assert.equal(made('set', number, name).length, 0, 'no setAttribute for ' + name);
	}
	for (const call of calls) if (call.op === 'set') assert.ok(call.value != null, 'setAttribute with a nullish value for ' + call.name);
	calls = [];
}
`;

const VARS = ['v', 'w', 't', 'o', 'xs'];
const STATE = `class State {\n${VARS.map((v) => `\t${v} = $state.raw();\n`).join('')}}\nexport const state = new State();\n`;
const VALUES = `export const fn = [() => 0, () => 1, { k: { l: 1 } }, [1, [2]]];\n`;
const HEAD = '<svelte:options customRenderer="./renderer.js" />\n';

const scene = (c) => {
	const vars = VARS.filter((v) => v in c.steps[0]);
	const imports = Object.keys(c.comps ?? {}).map((n) => `\timport ${n} from './${n}.svelte';\n`).join('');
	return `${HEAD}<script>\n${imports}\timport { state } from './state.svelte.js';\n${vars.map((v) => `\tlet ${v} = $derived(state.${v});\n`).join('')}</script>\n${c.template}\n`;
};
const child = ({ props = {}, template }) => {
	const names = Object.entries(props).map(([n, d]) => (d === null ? n : `${n} = ${d}`));
	return `${HEAD}${names.length ? `<script>\n\tlet { ${names.join(', ')} } = $props();\n</script>\n` : ''}${template}\n`;
};

/** The expected results of a step as arguments of `check`. */
function expectation(step, previous) {
	const flat = new Map();
	const walk = (nodes) => nodes.forEach((n) => typeof n === 'object' && n.el && (flat.set(n.x, new Map(n.attrs)), walk(n.kids)));
	walk(previous?.tree ?? []);
	const of = (op) => step.calls.filter((c) => c[0] === op).map((c) => c.slice(1));
	// whether an equal value is set again is implementation-defined
	const set = of('set').filter(([x, k, v]) => !(flat.get(x)?.has(k) && js(flat.get(x).get(k)) === js(v)));
	const node = (n) =>
		typeof n === 'string' ? js(n) : n.el ? `[${n.x}, ${js(n.el)}, ${n.attrs.length ? `{ ${n.attrs.map(([k, v]) => `${key(k)}: ${modelCode(v)}`).join(', ')} }` : '{}'}, [${n.kids.map(node).join(', ')}]]` : `{ comment: ${js(n.c)} }`;
	const rows = (xs) => `[${xs.map((r) => `[${r.map((x) => modelCode(x)).join(', ')}]`).join(', ')}]`;
	return `[${step.tree.map(node).join(', ')}], { created: ${js(of('el').flat().sort())}, comments: ${js(of('c').flat().sort())}, set: ${rows(set)}, removed: ${rows(of('rem'))} }`;
}

function files(c, steps) {
	const at = (s) => code(s);
	const usesFn = (s) => /\bfn\[/.test(s);
	const checks = steps.map((r, i) => `${i ? `		instance.set(${at(c.steps[i])});\n		flushSync();\n` : ''}		check(assert, elements, ${expectation(r, steps[i - 1])});\n`).join('');
	const out = {
		'renderer.js': RENDERER,
		'state.svelte.js': STATE,
		'values.js': VALUES,
		'Scene.svelte': scene(c),
		'main.svelte': `<script>\n\timport Scene from './Scene.svelte';\n\timport { state } from './state.svelte.js';\n\timport { fn } from './values.js';\n\timport { check } from './renderer.js';\n\n\tObject.assign(state, ${at(c.steps[0])});\n\texport const set = (values) => Object.assign(state, values);\n\texport { fn, check };\n</script>\n<Scene />\n`,
		'test.js': `import { defineTest } from '#harness';

// Generated by tools/lean-packages/${KEY}.js
export default defineTest({
	spec: [${c.spec.map((s) => `'renderer.${s}'`).join(', ')}],
	description: ${js(c.description)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true }${c.preserve ? ', preserveComments: true' : ''} },
	test({ instance, flushSync, assert }) {
		const { check${usesFn(checks) ? ', fn' : ''} } = instance;
		const elements = new Map();
${checks}	}
});
`
	};
	for (const [n, x] of Object.entries(c.comps ?? {})) out[n + '.svelte'] = child(x);
	return out;
}

/* ------------------------------------------------------------------ cases */

const TREE = ['tree.elements', 'tree.comments', 'tree.markers'];
const ATTR = ['attr.name-case', 'attr.value-as-is', 'attr.text-value', 'attr.boolean', 'attr.nullish', 'attr.update', 'attr.style-static'];
const DYN = 'construct.svelte-element';
const each = (name, values, rest = {}) => values.map((v) => ({ [name]: v, ...rest }));

const COMMENTS = {
	template: '<!--note 1--><box><!--note 2-->a <!--note 3--> b</box><i><!--note 4--></i>{#if v}<!--note 5--><b></b>{:else}<!--note 6--><!--note 6-->{/if}<Child><!--note 7-->{v}</Child><svelte:element this={t}><!-- not a marker --><!--note 8--></svelte:element>',
	comps: { Child: { props: { children: null }, template: '<!--note 9-->{@render children()}<!--note 10-->' } },
	steps: [{ v: 1, t: 'x' }, { v: 0, t: 'x' }, { v: 2, t: 'y' }]
};
// a comment whose data does not start with "note" would be taken for a marker
COMMENTS.template = COMMENTS.template.replace('<!-- not a marker -->', '<!--note-->');

/** @type {any[]} */
const cases = [
	{
		name: 'element-names',
		spec: ['tree.elements'],
		description: 'Elements are created with their names as written: upper case letters, hyphens and colons, and names that are special in HTML, in blocks and components',
		template:
			'<scrollView><my-Item></my-Item><ns:item-One><linearGradient /></ns:item-One></scrollView><template><item a={v}>{v}</item></template><select><option>x</option><selectedcontent></selectedcontent></select><svg><foreignObject><DIV-x /></foreignObject></svg><table>{#if v}<tr><P-q></P-q></tr>{/if}</table><noScript a={v}>{v}</noScript><input /><Child />',
		comps: { Child: { template: '<title>x</title><img /><body-Part /><script-X />' } },
		steps: each('v', [1, 0, 2])
	},
	{ ...COMMENTS, name: 'comments-preserved', spec: ['tree.comments', 'tree.markers'], preserve: true, description: 'With preserveComments, the comments of the markup are created with their data, in elements, blocks, components and svelte:element' },
	{ ...COMMENTS, name: 'comments-removed', spec: ['tree.comments', 'tree.markers'], description: 'Without preserveComments, the comments of the markup are not created' },
	{
		name: 'markers-empty',
		spec: ['tree.markers'],
		description: 'Blocks, snippets, components and svelte:element without content give no empty texts and no elements',
		template: '{#if v}{/if}{#each xs as x}{/each}{#each xs as x}{:else}{/each}{#key v}{/key}{#await v then x}{/await}{#snippet s()}{/snippet}{@render s()}<Child /><Child>{#if v}{/if}</Child><svelte:element this={t} /><svelte:boundary></svelte:boundary><box>{#if v}{/if}{@render s()}</box>',
		comps: { Child: { props: { children: null }, template: '{@render children?.()}' } },
		steps: [{ v: 1, xs: [1, 2], t: null }, { v: 0, xs: [], t: '' }, { v: 2, xs: [3], t: null }]
	},
	{
		name: 'markers-texts',
		spec: ['tree.markers'],
		description: 'Texts next to blocks, components and snippets are not merged with or separated by other texts',
		template: 'a{#if v}b{v}{:else}c{/if}d{#each xs as x (x)}{x},{:else}none{/each}{w}{#key w}{w}{/key}<Child>e{w}</Child>{#snippet s(x)}<b>{x}</b>f{/snippet}{@render s(w)}{@render s(v)}g',
		comps: { Child: { props: { children: null, p: "'z'" }, template: '{p}{@render children()}{p}' } },
		steps: [{ v: 1, w: '', xs: ['p', 'q'] }, { v: 0, w: 'W', xs: [] }, { v: 2, w: '', xs: ['q', 'r', 'p'] }]
	},
	{
		name: 'attribute-names',
		spec: ['attr.name-case'],
		description: 'Attribute names and spread keys are passed as written, also names that a DOM component changes or sets as properties',
		template: '<box fooBar={v} FOO="x" aria-Label={v} data-Foo viewBox="0 0" xlink:href={v} tabIndex={v} readonly formNoValidate={v} contentEditable={v} ACCEPT-charset="u"></box><box {...o} noValidate={v}></box><svelte:element this={t} srcObject={v} innerHTML={v} Is="x"></svelte:element>',
		steps: [
			{ v: 1, t: 'x', o: { fooBaz: 1, 'X-y': 'a', READONLY: true, className: 'b', htmlFor: 'c' } },
			{ v: 2, t: 'x', o: { FooBaz: 1, 'x-y': 'a', readOnly: true, className: 'd' } }
		]
	},
	{
		name: 'values',
		spec: ['attr.value-as-is', 'attr.text-value', 'attr.update', 'attr.nullish'],
		description: 'Values of every type are passed as they are, from a plain and a quoted expression tag, and false is not nullish',
		template: '<box a={v} b="{v}" disabled={v} hidden="{v}" defaultValue={v} autofocus={v} muted={v}></box>',
		steps: each('v', [0, true, false, [1, 'x', [null]], { k: { l: 1 } }, F0, F1, O0, O1, '', null, 'x', undefined, 7, '7'])
	},
	{
		name: 'values-spread',
		spec: ['attr.value-as-is', 'attr.update', 'attr.nullish'],
		description: 'The values of a spread and the attributes of svelte:element are passed as they are, also value, checked and selected',
		template: '<box {...o} a={v}></box><svelte:element this={t} b={v} c="{v}" {...o}></svelte:element>',
		steps: [0, true, false, [1, 'x'], { k: 1 }, O0, O1, '', null, 'x', undefined, -7].map((v) => ({ v, t: 'x', o: { p: v, value: v, checked: v, selected: v, disabled: v } }))
	},
	{
		name: 'values-literal',
		spec: ['attr.value-as-is', 'attr.text-value', 'attr.nullish'],
		description: 'The values of expressions without state are passed as they are, and a null or undefined literal is not set',
		template: `<box a={42} b="{false}" c={true} d={null} e={undefined} f={[1, 'a']} g={{ k: 1 }} h={'s'} i="{''}" j={0}></box><svelte:element this={t} a={42} b={false} c={null} d="{'s'}"></svelte:element>`,
		steps: [{ t: 'x' }]
	},
	{
		name: 'text-values',
		spec: ['attr.text-value', 'attr.update'],
		description: 'A text is passed as a String, with character references decoded, and a mixed value as the concatenated String',
		template: `<box a="x" b="" c='q&amp;r' d="a{v}b{w}" e="{v}{w}" f=plain g=" {v}" h="42" i="true"></box><svelte:element this={t} a="42" b="{v}-{w}" {...o}></svelte:element><box {...o} m="{w}{v}" n=""></box>`,
		steps: [
			{ v: 1, w: 'z', t: 'x', o: {} },
			{ v: false, w: 'z', t: 'x', o: {} },
			{ v: null, w: 2, t: 'x', o: {} }
		]
	},
	{
		name: 'boolean',
		spec: ['attr.boolean'],
		description: 'An attribute without a value is the empty String or true, on elements with and without a spread and on svelte:element; a prop without a value is true',
		template: '<box a disabled hidden autofocus muted></box><box {...o} a readonly></box><svelte:element this={t} a selected></svelte:element><Child p />',
		comps: { Child: { props: { p: null }, template: '<c a={p} b="{p}" {...{ d: p }}></c>' } },
		steps: [
			{ t: 'x', o: { a: 1, readonly: null } },
			{ t: 'x', o: { b: 2 } }
		]
	},
	{
		name: 'nullish',
		spec: ['attr.nullish', 'attr.update'],
		description: 'Null and undefined remove an attribute that was set, and are not set initially; only the attributes that change are touched',
		template: '<box a={v} b={w} c="{v}" {...o}></box>{#each xs as x (x)}<i d={v} e={x} f={w}></i>{/each}<b g={v} h={w}></b>',
		steps: [
			{ v: null, w: undefined, o: { p: null, q: undefined }, xs: [1] },
			{ v: 1, w: undefined, o: { p: 1, q: 2 }, xs: [2, 1] },
			{ v: 1, w: 'x', o: { p: undefined, q: 2 }, xs: [2, 1] },
			{ v: undefined, w: 'x', o: { p: 3 }, xs: [1] },
			{ v: null, w: null, o: {}, xs: [1, 3] },
			{ v: false, w: 0, o: { q: false }, xs: [3] }
		]
	},
	{
		name: 'spread-order',
		spec: ['attr.update', 'attr.nullish'],
		description: 'The last item for a name gives the value, also when it is nullish, and the attributes follow the spreads',
		template: '<box a={v} {...o} b={w}></box><box {...o} a={v} {...w}></box>',
		steps: [
			{ v: 1, w: null, o: { a: 2, b: 3 } },
			{ v: 1, w: { a: 5 }, o: { b: 3 } },
			{ v: null, w: { b: null }, o: { a: 0, b: 3 } },
			{ v: 4, w: null, o: {} }
		]
	},
	{
		name: 'style-static',
		spec: ['attr.style-static'],
		description: 'A style attribute that is text is set to that text without changes, also when it is empty, with other attributes, a spread and on svelte:element',
		template: '<box style="color: red"></box><box style=""></box><box style="  not a:style ;; " a={v}></box><box {...o} style=""></box><box style="b" {...o}></box><box style="x:y" class:on={v}></box><svelte:element this={t} style="COLOR:Red"></svelte:element><svelte:element this={t} style=""></svelte:element>',
		steps: [
			{ v: 1, t: 'x', o: { p: 1 } },
			{ v: 0, t: 'x', o: { q: 2 } }
		]
	},
	{
		name: 'svelte-element',
		spec: [DYN, 'tree.elements', 'tree.markers'],
		description: 'svelte:element creates an element with the value of this, keeps it while the value is equal, and creates another one when it changes; a falsy value gives no element',
		template: '<svelte:element this={t} a={v}>{v}<i b={v}></i></svelte:element>',
		steps: [
			{ t: 'scrollView', v: 1 },
			{ t: 'scrollView', v: 2 },
			{ t: 'ScrollView', v: 2 },
			{ t: 'ns:a-B', v: 3 },
			{ t: null, v: 3 },
			{ t: 'x', v: 4 },
			{ t: '', v: 4 },
			{ t: undefined, v: 5 },
			{ t: 'x', v: 5 },
			{ t: 'input', v: 5 }
		]
	},
	{
		name: 'svelte-element-literal',
		spec: [DYN],
		description: 'svelte:element with a text or a constant as the value of this, and with a changing tag below one that stays',
		template: `<svelte:element this="my-Box" a={v}>{v}</svelte:element><svelte:element this="{'Lit'}"></svelte:element><svelte:element this="Outer"><svelte:element this={t} a={v}><svelte:element this="Inner">{v}</svelte:element></svelte:element></svelte:element>`,
		steps: [
			{ t: 'Inner', v: 1 },
			{ t: 'Outer', v: 1 },
			{ t: 'Outer', v: 2 },
			{ t: null, v: 2 },
			{ t: 'Inner', v: 3 }
		]
	},
	{
		name: 'autofocus',
		spec: ['attr.value-as-is', 'attr.boolean', 'attr.update'],
		description: 'A truthy autofocus is passed as it is, also in a spread and on svelte:element',
		template: '<box autofocus={v}></box><box {...o}></box><svelte:element this={t} autofocus={v}></svelte:element>',
		steps: [1, 'yes', true, null, 2].map((v) => ({ v, t: 'x', o: { autofocus: v } }))
	},
	{
		name: 'svelte-element-nested',
		spec: [DYN],
		description: 'svelte:element in keyed items, components and other dynamic elements: only the elements whose tag changes are created again, with their content',
		template: `<svelte:element this={t}><svelte:element this={'Fixed'} a={t}><u></u></svelte:element></svelte:element>{#each xs as x (x)}<svelte:element this={x} a={x}>{x}</svelte:element>{/each}<Child tag={w}><s></s></Child>`,
		comps: { Child: { props: { tag: null, children: null }, template: '<svelte:element this={tag}>{@render children()}</svelte:element><after />' } },
		steps: [
			{ t: 'a', w: 'p', xs: ['x', 'y'] },
			{ t: 'a', w: 'q', xs: ['y', 'x', 'z'] },
			{ t: 'b', w: 'q', xs: ['z', 'Y'] }
		]
	}
];

/* ------------------------------------------------------------------ random templates */

const VALUES_OF = {
	v: [0, 1, '', 'a', null, undefined, false, true],
	w: ['', 'b', 2, null, 'cD'],
	t: ['box', 'Box', 'my-Tag', null, ''],
	o: [{}, { p: 1 }, { p: null, Qq: 'x' }, { Qq: false, style: 's:t' }, { p: 'z', 'a-B': 0 }],
	xs: [[], [1], [2, 1], [1, 2, 3], [3, 2]]
};

function randomCase(rng, i) {
	let ids = 0;
	const NAMES = ['box', 'viewBox', 'a-b', 'x:Yz', 'button', 'template', 'li'];
	const attributes = (scope) => {
		const names = ['Aa', 'bB', 'data-X', 'title', 'hidden', 'c:d'].filter(() => rng.chance(0.4));
		const items = names.map((n) => n + rng.pick(['', '="t"', '=""', ...scope.flatMap((x) => [`={${x}}`, `="{${x}}"`, `="k{${x}}"`])]));
		if (rng.chance(0.25)) items.splice(rng.int(0, items.length), 0, '{...o}');
		if (rng.chance(0.15)) items.push(`style="${rng.pick(['', 'e:f'])}"`);
		return items.map((x) => ' ' + x).join('');
	};
	const nodes = (d, scope) => {
		const s = Array.from({ length: rng.int(1, 3) }, () => node(d, scope)).join('');
		return /^\s*<!--[^>]*-->\s*$/.test(s) ? s + '<leaf />' : s;
	};
	const filled = (s) => (/^(\s|<!--[^>]*-->)*$/.test(s) ? s + '<leaf />' : s);
	const node = (d, scope) => {
		if (d === 0 || rng.chance(0.15)) return rng.pick(['t', ' ', `{${rng.pick(scope)}}`, `<!--note ${++ids}-->`, '<leaf />']);
		const id = 'n' + ++ids;
		const inner = () => nodes(d - 1, scope);
		switch (rng.int(0, 11)) {
			case 0:
			case 1:
			case 2: {
				const name = rng.pick(NAMES);
				return `<${name}${attributes(scope)}>${inner()}</${name}>`;
			}
			case 3:
				return `<svelte:element this=${rng.chance(0.8) ? '{t}' : '"Lit"'}${attributes(scope)}>${inner()}</svelte:element>`;
			case 4:
				return `{#if ${rng.pick(scope)}}${inner()}{:else}${inner()}{/if}`;
			case 5:
				return `{#each xs as ${id}${rng.chance(0.6) ? ` (${id})` : ''}}${nodes(d - 1, [...scope, id])}{:else}${filled(inner())}{/each}`;
			case 6:
				return `{#key ${rng.pick(['v', 'w'])}}${inner()}{/key}`;
			case 7:
				return `<Child p${rng.chance(0.8) ? `={${rng.pick(scope)}}` : ''}>${filled(inner())}</Child>`;
			case 8:
				return `<g>{#snippet s${id}(x${id})}${nodes(d - 1, ['v', `x${id}`])}{/snippet}{@render s${id}(w)}{@render s${id}(${rng.pick(scope)})}</g>`;
			case 9:
				return `<svelte:boundary>${inner()}</svelte:boundary>`;
			case 10:
				return `{#if ${rng.pick(scope)}}{@const ${id} = ${rng.pick(scope)}}${nodes(d - 1, [...scope, id])}{/if}`;
			default:
				return `{#await v then ${id}}${nodes(d - 1, [...scope, id])}{/await}`;
		}
	};
	const state = () => Object.fromEntries(VARS.map((v) => [v, rng.pick(VALUES_OF[v])]));
	return {
		name: `random-${String(i + 1).padStart(2, '0')}`,
		spec: [...TREE, ...ATTR, DYN],
		description: 'A random template with elements, attributes, blocks, components and svelte:element, and changes of its state',
		preserve: i % 2 === 0,
		template: nodes(3, ['v', 'w']) + nodes(3, ['v', 'w']),
		comps: { Child: { props: { p: null, children: null }, template: '<c-H p={p}>{@render children?.()}</c-H><!--note c-->' } },
		steps: [state(), state(), state(), state()]
	};
}

if (fuzz) cases.length = 0;
const RANDOM = fuzz ? option('--runs', 200) : 10;
for (let seed = option('--seed', 700), i = 0; i < RANDOM; seed++) {
	const c = randomCase(rngOf(seed), i);
	// a small template tests little, and a large one is hard to read
	if (c.template.length < 250 || c.template.length > 900) continue;
	// for example li in li, which the parser closes (element_invalid_closing_tag_autoclosed)
	if (!accepted(scene(c))) continue;
	cases.push(c);
	i++;
}

/* ------------------------------------------------------------------ output */

const sources = cases.flatMap((c) => [scene(c), ...Object.values(c.comps ?? {}).map(child)]);
const asts = await parse(sources);
let next = 0;
const inputs = cases.map((c) => ({
	component: asts[next++],
	comps: Object.entries(c.comps ?? {}).map(([name, x]) => ({ name, props: Object.entries(x.props ?? {}), component: asts[next++] })),
	preserveComments: !!c.preserve,
	steps: c.steps.map((s) => Object.entries(s).map(([k, v]) => [k, toModel(v)]))
}));
const results = model(inputs.flatMap((x) => [{ ...x, bareTrue: false }, { ...x, bareTrue: true }]));

/** @type {Map<string, string>} */
const output = new Map();
cases.forEach((c, i) => {
	const steps = merge(results[2 * i], results[2 * i + 1]);
	for (const [f, s] of Object.entries(files(c, steps))) output.set(`${c.name}/${f}`, s);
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
