#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-22-custom-renderers-08 from the Lean models of
 * formal/lean/SvelteElements/Pkg22CustomRenderers08*.lean (Annex D.12) and
 * formal/lean/SvelteRender/Pkg22CustomRenderers08*.lean (Annex D.6).
 *
 *   node tools/lean-packages/22-custom-renderers-08.js [--check] [--model <svelte-model>]
 *
 * - `shared-*`: crossings that share containers. After the first microtask after a mount, and in a user effect of every
 *   update, the content of the target and of every shared container is that of the model.
 * - `hydrate-*`: a DOM component with custom renderer components in it is hydrated, updated and unmounted. The elements and
 *   texts of the server stay, and the trees and the calls of `destroy` are those of the model.
 * - `events-*`: events that are dispatched in the DOM content of a container, which is in the document or not, call the
 *   handlers that the model gives.
 * - `object-*`: content of a renderer that has neither `embed` nor `host`: the trees are those of the model.
 *
 * In all tests the renderers are proxies that record which properties are read: only those that the model lists.
 *
 * The order of crossings whose host nodes are in different trees is implementation-defined; where a container of the model
 * has such crossings, it is not compared (`free`).
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model. `--fuzz <directory> --runs <n> --seed <s>` writes only
 * random programs with shared containers to another directory.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '22-custom-renderers-08';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const args = process.argv.slice(2);
const option = (name, value) => (args.includes(name) ? args[args.indexOf(name) + 1] : value);
const fuzz = option('--fuzz', null);
const OUT = fuzz ? path.resolve(fuzz) : path.join(ROOT, 'tests/suite/90-formal-pkg-' + KEY);
const check = args.includes('--check');
const BIN = path.resolve(option('--model', process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model')));

/** @param {string} command @param {any[]} inputs */
function model(command, inputs) {
	if (!inputs.length) return [];
	const res = spawnSync(BIN, [command], { cwd: ROOT, input: JSON.stringify(inputs), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.error ?? ''} ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	const out = JSON.parse(res.stdout);
	inputs.forEach((x, i) => {
		if (out[i] === null || out[i].error) throw new Error(`model: ${JSON.stringify(out[i])} for ${JSON.stringify(x).slice(0, 600)}`);
	});
	return out;
}

/** The renderers as the model names them. */
const RENDERERS = { dom: null, a: [0, true, true], z: [1, true, true] };
const js = (x) => JSON.stringify(x);

/* ------------------------------------------------------------------ the code of the tests */

const RECORD = `import { mount, unmount } from 'svelte';

/** The properties of renderer objects that were read. */
export const reads = new Set();

const isDom = (node) => node instanceof Node;
const childrenOf = (node) => [...(isDom(node) ? node.childNodes : node.children)];

/** A custom renderer whose nodes are objects, without \`embed\` and \`host\`. */
export function make() {
	const node = (type, rest) => ({ type, parent: null, ...rest });
	const remove = (node) => {
		if (!node.parent) return;
		node.parent.children.splice(node.parent.children.indexOf(node), 1);
		node.parent = null;
	};
	return {
		createFragment: () => node('fragment', { children: [] }),
		createElement: (name) => node('element', { name, attributes: {}, listeners: [], children: [] }),
		createText: (data) => node('text', { data }),
		createComment: (data) => node('comment', { data }),
		getNodeType: (node) => node.type,
		getText: (node) => node.data,
		setText(node, text) {
			node.data = text;
		},
		getAttribute: (element, name) => element.attributes[name] ?? null,
		setAttribute(element, name, value) {
			element.attributes[name] = value;
		},
		removeAttribute(element, name) {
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
		addEventListener(element, type, handler, options) {
			element.listeners.push([type, !!options?.capture]);
		},
		removeEventListener() {}
	};
}

/** The renderer object that components get: it records which of its properties are read. */
export function observed(renderer) {
	const read = (key) => void reads.add(String(key));
	return new Proxy(renderer, {
		get: (target, key) => (read(key), target[key]),
		has: (target, key) => (read(key), key in target),
		getOwnPropertyDescriptor: (target, key) => (read(key), Reflect.getOwnPropertyDescriptor(target, key)),
		ownKeys: (target) => (read('the keys'), Reflect.ownKeys(target))
	});
}

export const append = (renderer, parent, node) => (renderer ? renderer.insert(parent, node, null) : parent.append(node));

/** The children of a node without markers, each as \`show\` gives it; adjacent texts are one. */
export function view(parent, show = (node, name, kids) => [name, kids()]) {
	const out = [];
	for (const node of childrenOf(parent)) {
		const type = isDom(node) ? { 1: 'element', 3: 'text' }[node.nodeType] : node.type;
		if (type === 'element') out.push(show(node, isDom(node) ? node.localName : node.name, (n = node) => view(n, show)));
		else if (type === 'text' && node.data !== '') {
			if (typeof out.at(-1) === 'string') out.push(out.pop() + node.data);
			else out.push(node.data);
		}
	}
	return out;
}

export function checkReads(assert, listed) {
	assert.deepEqual([...reads].filter((key) => !listed.includes(key)), [], 'the properties of a renderer that are not listed');
}

export { mount, unmount };
`;

const SHARED = `import { make, observed, append, view, mount, unmount, checkReads } from './record.js';

/** The shared containers, and which one each guest gets; another guest gets a new container. */
let boxes = [];
let named = new Map();

const createNode = (host) => (host ? host.createElement('link') : document.createElement('link'));
const createBox = (guest) => (guest ? guest.createFragment() : document.createElement('div'));

function connect(host, guest) {
	return { node: createNode(host), container: named.has(guest) ? boxes[named.get(guest)] : createBox(guest) };
}
function renderer() {
	const base = make();
	const it = observed(base);
	base.embed = ({ host }) => connect(host, it);
	base.host = ({ guest }) => connect(it, guest);
	return it;
}
export const a = renderer();
export const z = renderer();
const renderers = { dom: null, a, z };

let target;
let seen;
const snapshot = () => ({ target: view(target), boxes: boxes.map((box) => view(box)) });
/** Called by a user effect. */
export const see = () => void (seen = snapshot());

/** Mounts a component, and compares what code sees after the first microtask, and what a user effect sees in each update. */
export async function run(assert, flushSync, Component, { host, guests, set }, steps, listed) {
	boxes = guests.map((guest) => createBox(renderers[guest]));
	named = new Map(guests.map((guest, i) => [renderers[guest], i]));
	const renderer = renderers[host];
	target = renderer ? renderer.createFragment() : document.createElement('main');
	const app = mount(Component, { target, ...(renderer && { renderer }) });
	await null;
	const compare = (actual, expected, what) => {
		actual.boxes = actual.boxes.map((box, i) => (expected.boxes[i] ? box : null));
		assert.deepEqual(actual, expected, what);
	};
	compare(snapshot(), steps[0].view, 'after the first microtask');
	flushSync();
	for (const { values, view: expected } of steps.slice(1)) {
		seen = undefined;
		set(values);
		flushSync();
		compare(seen, expected, 'a user effect after ' + JSON.stringify(values));
		compare(snapshot(), expected, 'after ' + JSON.stringify(values));
	}
	unmount(app);
	flushSync();
	assert.deepEqual(snapshot(), { target: [], boxes: boxes.map(() => []) }, 'after unmount');
	checkReads(assert, listed);
}
`;

const HYDRATE = `import { make, observed, append, view, unmount, checkReads } from './record.js';

let answers = [];
let calls = 0;
let log = [];
const crossings = [];
const ids = new Map([[null, 'dom']]);

const create = (renderer, [type, data]) => {
	if (type === 'el') return renderer ? renderer.createElement(data) : document.createElement(data);
	if (type === 'text') return renderer ? renderer.createText(data) : document.createTextNode(data);
	return renderer ? renderer.createFragment() : document.createDocumentFragment();
};
const parentOf = (node) => (node instanceof Node ? node.parentNode : node.parent);

/** Whether a node is in the target: the way up from a container goes on at the node of its crossing. */
function attached(node) {
	for (;;) {
		const up = parentOf(node) ?? crossings.find((crossing) => crossing.container === node)?.node;
		if (!up) return node === document.documentElement || node === document;
		node = up;
	}
}
const kinds = (node) => ['el', node instanceof Node ? node.localName : node.name];
const tree = (parent) =>
	view(parent, (node, name, kids) => {
		const n = crossings.findIndex((crossing) => crossing.node === node);
		if (n !== -1) return { cross: ids.get(crossings[n].guest), n, node: kinds(node), kids: kids(crossings[n].container) };
		return { el: name, r: node instanceof Node ? 'dom' : 'custom', kids: kids() };
	});

function connect(host, guest) {
	const { node, box, old } = answers[calls++];
	const crossing = { guest, node: create(host, node), container: create(guest, box) };
	for (const kind of old) append(guest, crossing.container, create(guest, kind));
	const n = crossings.push(crossing) - 1;
	log.push({ open: n, host: ids.get(host), guest: ids.get(guest) });
	const { container } = crossing;
	return {
		node: crossing.node,
		container,
		destroy: () => void log.push({ destroy: n, container: tree(container), nodes: [...(container.childNodes ?? container.children)].length, attached: attached(crossing.node) })
	};
}
function renderer(id) {
	const base = make();
	const it = observed(base);
	ids.set(it, id);
	base.embed = ({ host }) => connect(host, it);
	base.host = ({ guest }) => connect(it, guest);
	return it;
}
export const a = renderer(0);
export const z = renderer(1);

/** Throws while \`value\` is true. */
export const oops = (value) => {
	if (value) throw new Error('oops');
	return '';
};

let before;
/** All elements and texts below a node, in document order, without those of crossings. */
const nodesOf = (parent) =>
	[...parent.childNodes].flatMap((node) =>
		node.nodeType === 8 || crossings.some((crossing) => crossing.node === node) || (node.nodeType === 3 && node.data === '') ? [] : [node, ...nodesOf(node)]
	);
/** Called when the root component starts: the target has the content of the server. */
export function start(list) {
	answers = list;
	const target = document.querySelector('main');
	before = { nodes: nodesOf(target), tree: tree(target) };
}

/** Compares the hydrated content, each update and the unmount with the model. */
export function run(assert, flushSync, app, target, set, server, steps, listed) {
	assert.deepEqual(before.tree, server, 'the content of the server');
	assert.deepEqual(nodesOf(target).length, before.nodes.length, 'the nodes outside crossings');
	nodesOf(target).forEach((node, i) => assert.ok(node === before.nodes[i], 'the node ' + i + ' of the server is hydrated'));
	for (const [i, step] of steps.entries()) {
		const what = i === 0 ? 'hydrate' : step.set ? 'set ' + JSON.stringify(step.set) : 'unmount';
		if (step.set) set(step.set);
		else if (i) unmount(app);
		flushSync();
		// whether an update creates or destroys first is not specified
		for (const kind of ['open', 'destroy']) {
			const of = (list) => list.filter((entry) => kind in entry);
			assert.deepEqual(of(log), of(step.log), what + ': the entries ' + kind);
		}
		assert.deepEqual(tree(target), step.tree, what + ': the content of the target');
		log = [];
	}
	checkReads(assert, listed);
}
`;

const EVENTS = `import { make, observed, append, mount, unmount, checkReads } from './record.js';

/** The elements by their keys, and the labels of the handlers that were called. */
const elements = {};
let calls = [];

/** An action: registers an element with its key. */
export const key = (node, k) => void (elements[k] = node);
/** An event handler with a label. */
export const hit = (label, stop) => (event) => {
	calls.push(label);
	if (stop) event.stopPropagation();
};

/** A renderer whose container for DOM content has the key \`k\`. */
export function renderer(k) {
	const base = make();
	base.embed = () => ({ node: document.createElement('canvas'), container: base.createFragment() });
	base.host = () => ({ node: base.createElement('canvas'), container: (elements[k] = document.createElement('div')) });
	return observed(base);
}

const find = (target) => ({ window, document, body: document.body })[target] ?? elements[target];

export function run(assert, flushSync, Component, renderer, set, steps, listed) {
	let root = document.body.appendChild(document.createElement('div'));
	const user = [];
	const app = mount(Component, renderer ? { renderer, target: renderer.createFragment() } : { target: root });
	flushSync();
	for (const [name, ...step] of steps) {
		if (name === 'on') {
			const args = [step[1], hit(step[3]), step[2]];
			find(step[0]).addEventListener(...args);
			user.push(() => find(step[0]).removeEventListener(...args));
		} else if (name === 'connect') find(step[1]).append(elements[step[0]]);
		else if (name === 'disconnect') elements[step[0]].remove();
		else if (name === 'set') {
			set(...step);
			flushSync();
		} else if (name === 'fire') {
			calls = [];
			find(step[0]).dispatchEvent(new Event(step[1], { bubbles: step[2] }));
			assert.deepEqual(calls, step[3], step[1] + ' on ' + step[0]);
		}
	}
	unmount(app);
	flushSync();
	for (const off of user) off();
	root.remove();
	checkReads(assert, listed);
}
`;

const OBJECT = `import { make, observed, view, mount, unmount, checkReads } from './record.js';

export const renderer = observed(make());
export const handler = () => {};

const tree = (target) => view(target, (node, name, kids) => [name, Object.entries(node.attributes).sort(), node.listeners, kids()]);

/** Mounts, updates and unmounts content with the renderer, which has neither \`embed\` nor \`host\`. */
export function run(assert, flushSync, Component, set, steps, listed) {
	assert.equal('embed' in renderer || 'host' in renderer, false);
	const target = renderer.createFragment();
	const app = mount(Component, { target, renderer });
	for (const { values, last, tree: expected } of steps) {
		if (values) set(values);
		if (last) unmount(app);
		flushSync();
		assert.deepEqual(tree(target), expected, last ? 'after unmount' : values ? 'after ' + JSON.stringify(values) : 'after mount');
	}
	checkReads(assert, listed);
}
`;

/* ------------------------------------------------------------------ programs */

const v = (x) => ['var', x];
/** An element. In an \`object\` program, \`attributes\` are \`{ name: name in the scope }\`, and \`events\` \`[type, capture]\`. */
const el = (name, ...kids) => ['el', name, kids];
const rich = (name, attributes, events, ...kids) => ['el', name, kids, Object.entries(attributes), events];
/** A component of the renderer \`r\`. It sees the names of the state and of the items around it. */
const comp = (name, r, ...kids) => ['comp', name, r, kids];
const when = (x, kids, otherwise = []) => ['if', x, kids, otherwise];
const each = (x, item, ...kids) => ['each', x, item, kids];
/** A boundary with a `failed` snippet, whose content does not throw when it is rendered first. */
const boundary = (failed, ...kids) => ['bnd', failed, kids];
/** An expression tag that throws while `x` is true. */
const oops = (x) => ['oops', x];
/** A construct that shows its content: `key`, `snippet` or `boundary`. */
const wrap = (how, ...kids) => ['wrap', how, kids];
/** An element with another syntax: `svelte:element`, and attributes in a spread. */
const dynamic = (name, attributes, ...kids) => ['el', name, kids, Object.entries(attributes), [], true];

/** The template as the model reads it, for a kind of program. */
const plain = (t, kind) => {
	if (typeof t === 'string') return [t];
	const all = (kids) => kids.flatMap((k) => plain(k, kind));
	switch (t[0]) {
		case 'el':
			return [kind === 'object' ? ['el', t[1], t[3] ?? [], t[4] ?? [], all(t[2])] : ['el', t[1], all(t[2])]];
		case 'comp':
			if (kind === 'object') return all(t[3]);
			return [kind === 'hydrate' ? ['comp', t[1], RENDERERS[t[2]], scopeNames.map((x) => [x, x]), all(t[3])] : ['comp', t[1], RENDERERS[t[2]], all(t[3])]];
		case 'if':
			return [['if', t[1], all(t[2]), all(t[3])]];
		case 'each':
			return [['each', t[1], t[2], all(t[3])]];
		case 'bnd':
			return [['bnd', false, all(t[1]), null, all(t[2])]];
		case 'wrap':
			return all(t[2]);
	}
	return [t];
};
/** All names that a program can use. */
const scopeNames = ['s', 'b', 'c', 'l', 'k', 'i', 'j', 'u', 'w'];

/** The files of the components of a program. \`script\` is added to the root component. */
function sources(root, lib, script = '') {
	/** @type {Record<string, string>} */
	const out = {};
	const component = ([, name, r, body], outer, top) => {
		const imports = new Set();
		const used = new Set();
		const ref = (x, locals) => {
			if (locals.includes(x)) return x;
			if (outer.includes(x)) return used.add(x), x;
			imports.add("\timport { state } from './state.svelte.js';\n");
			return 'state.' + x;
		};
		const nodes = (kids, locals) => kids.map((t) => node(t, locals)).join('');
		const node = (t, locals) => {
			if (typeof t === 'string') return t;
			switch (t[0]) {
				case 'var':
					return `{${ref(t[1], locals)}}`;
				case 'oops':
					imports.add(`\timport { oops } from './${lib}.js';\n`);
					return `{oops(${ref(t[1], locals)})}`;
				case 'bnd':
					return `<svelte:boundary>${nodes(t[2], locals)}{#snippet failed()}${nodes(t[1], locals)}{/snippet}</svelte:boundary>`;
				case 'wrap': {
					const inner = nodes(t[2], locals);
					if (t[1] === 'key') return `{#key ${ref('s', locals)}}${inner}{/key}`;
					if (t[1] === 'snippet') return `{#snippet shown()}${inner}{/snippet}{@render shown()}`;
					return `<svelte:boundary>${inner}</svelte:boundary>`;
				}
				case 'el': {
					if (t[5]) return `<svelte:element this={'${t[1]}'} {...{ ${t[3].map(([k, x]) => `${k}: ${ref(x, locals)}`).join(', ')} }}>${nodes(t[2], locals)}</svelte:element>`;
					if (t[4]?.length) imports.add(`\timport { handler } from './${lib}.js';\n`);
					const more = [...(t[3] ?? []).map(([k, x]) => ` ${k}={${ref(x, locals)}}`), ...(t[4] ?? []).map(([type, capture]) => ` on${type}${capture ? 'capture' : ''}={handler}`)];
					return `<${t[1]}${more.join('')}>${nodes(t[2], locals)}</${t[1]}>`;
				}
				case 'comp': {
					imports.add(`\timport ${t[1]} from './${t[1]}.svelte';\n`);
					const props = component(t, [...new Set([...outer, ...locals])], false);
					for (const p of props) ref(p, locals);
					return `<${t[1]}${props.map((p) => ` {${p}}`).join('')} />`;
				}
				case 'if':
					return `{#if ${ref(t[1], locals)}}${nodes(t[2], locals)}${t[3].length ? `{:else}${nodes(t[3], locals)}` : ''}{/if}`;
				case 'each':
					return `{#each ${ref(t[1], locals)} as ${t[2]} (${t[2]})}${nodes(t[3], [...locals, t[2]])}{/each}`;
			}
			throw new Error(t[0]);
		};
		const template = nodes(body, []);
		if (top && script.includes('state')) imports.add("\timport { state } from './state.svelte.js';\n");
		const props = [...used].sort();
		const code = [...imports].sort().join('') + (props.length ? `\tlet { ${props.join(', ')} } = $props();\n` : '') + (top ? script : '');
		const options = r === 'dom' ? '' : `<svelte:options customRenderer="./${r}.js" />\n`;
		if (out[name + '.svelte']) throw new Error('two components ' + name);
		out[name + '.svelte'] = `${options}${code ? `<script>\n${code}</script>\n` : ''}${template}\n`;
		return props;
	};
	component(root, [], true);
	const renderers = new Set();
	const walk = (t) => {
		if (!Array.isArray(t)) return;
		if (t[0] === 'comp' && t[2] !== 'dom') renderers.add(t[2]);
		t.forEach(walk);
	};
	walk(root);
	for (const r of renderers) out[r + '.js'] = `export { ${lib === 'object' ? 'renderer' : r} as default } from './${lib}.js';\n`;
	return out;
}

const stateFile = (state) =>
	`export const state = $state(${js({ ...state, version: 0 })});\n/** Changes the state. */\nexport function set(values) {\n\tObject.assign(state, values);\n\tstate.version += 1;\n}\n`;

const scopesOf = (c) => {
	const scopes = [c.state];
	for (const s of c.steps ?? []) scopes.push({ ...scopes.at(-1), ...s });
	return scopes;
};

/** Adjacent texts as one. */
const merge = (kids) => {
	const out = [];
	for (const k of kids) {
		if (typeof k === 'string' && typeof out.at(-1) === 'string') out.push(out.pop() + k);
		else if (Array.isArray(k)) out.push([...k.slice(0, -1), merge(k.at(-1))]);
		else out.push(typeof k === 'string' ? k : { ...k, kids: merge(k.kids) });
	}
	return out;
};

const testFile = (c, modes, params, body) => `import { defineTest } from '#harness';

// Generated by tools/lean-packages/${KEY}.js
export default defineTest({
	spec: [${c.spec.map((s) => `'renderer.${s}'`).join(', ')}],
	description: ${js(c.description)},
	kind: 'runtime',
	modes: ['${modes}'],
	compileOptions: { experimental: { customRenderer: true } },
	test({ ${params.join(', ')} }) {
		return ${body};
	}
});
`;
const lines = (xs, depth = 2) => `[\n${xs.map((x) => '\t'.repeat(depth + 1) + js(x)).join(',\n')}\n${'\t'.repeat(depth)}]`;

/** @type {any[]} */
const cases = [];
const add = (kind, name, spec, description, rest) => cases.push({ kind, name: `${kind}-${name}`, spec, description, ...rest });

/* ------------------------------------------------------------------ shared containers */

const SHARE = ['cross.shared-container'];
const NEST = ['cross.shared-container', 'cross.shared-container-nested'];
for (const [guest, host] of [['a', 'dom'], ['dom', 'a'], ['z', 'a']]) {
	add('shared', `keyed-${guest}-in-${host}`, SHARE, `the contents of ${guest} in one container follow their host nodes in ${host} when the items of a keyed each block are moved, inserted and removed`, {
		host,
		guests: [guest],
		root: comp('Root', host, 'x', each('l', 'i', el('p', comp('One', guest, v('i'), el('b', v('s'))))), 'y'),
		state: { l: ['p', 'q', 'r'], s: '1' },
		steps: [{ l: ['r', 'q', 'p'] }, { l: ['r', 't', 'p', 'q'], s: '2' }, { l: ['q', 'u', 'r'] }, { l: [] }, { l: ['p', 'r'] }]
	});
}
add('shared', 'blocks', SHARE, 'a crossing that a block creates later has its content before that of the crossings after it in the host tree, at any depth', {
	host: 'dom',
	guests: ['a'],
	root: comp('Root', 'dom', when('b', [el('p', comp('One', 'a', 'one'))]), el('div', el('p', comp('Two', 'a', 'two')), when('c', [comp('Three', 'a', 'three')], [el('u', comp('Four', 'a', 'four'))])), comp('Five', 'a', 'five')),
	state: { b: false, c: false },
	steps: [{ c: true }, { b: true }, { c: false }]
});
add('shared', 'keyed-outer', SHARE, 'moving an element or an item moves all contents of the crossings in it, in their order, and content without a crossing moves nothing', {
	host: 'dom',
	guests: ['a'],
	root: comp('Root', 'dom', each('l', 'i', el('p', v('i')), each('k', 'j', comp('One', 'a', v('i'), v('j'), el('b'))), when('b', [comp('Two', 'a', 'two', v('i'))]))),
	state: { l: ['p', 'q'], k: ['v', 'w'], b: true },
	steps: [{ l: ['q', 'p'] }, { k: ['w', 'x', 'v'] }, { l: ['p', 'r', 'q'], k: ['v', 'w'], b: false }]
});
for (const [host, one, two] of [['dom', 'a', 'z'], ['a', 'dom', 'z'], ['a', 'z', 'dom']]) {
	add('shared', `nested-${two}-in-${one}-in-${host}`, NEST, `the contents of ${two} in one container follow their host nodes, which are in the contents of ${one} in another shared container`, {
		host,
		guests: [one, two],
		root: comp('Root', host, each('l', 'i', comp('One', one, v('i'), comp('Two', two, v('i'), el('b')), when('b', [comp('Three', two, 'x', v('i'))])))),
		state: { l: ['p', 'q', 'r'], b: false },
		steps: [{ l: ['r', 'p', 'q'] }, { b: true }, { l: ['q', 's', 'r', 'p'] }]
	});
}
add('shared', 'nested-again', NEST, 'the synchronization is repeated: a container that is registered before the containers that have its host nodes is ordered after they are', {
	host: 'a',
	guests: ['z', 'dom', 'a'],
	root: comp('Root', 'a', when('b', [comp('First', 'z', 'first')]), each('l', 'i', comp('One', 'dom', v('i'), comp('Two', 'a', v('i'), comp('Three', 'z', v('i')))))),
	state: { l: [], b: true },
	steps: [{ l: ['p', 'q', 'r'] }, { b: false }, { l: ['r', 'q', 'p'] }, { l: ['q', 's', 'p', 'r'] }],
	// the crossing of First and the others of its container have their host nodes in different trees
	free: { 1: [0] }
});

/** Random programs: the crossings of a container have their host nodes in one tree. @param {number} seed */
function random(seed) {
	let s = seed;
	const next = (n) => {
		s = (Math.imul(s, 1103515245) + 12345) >>> 0;
		return Math.floor((s / 2 ** 32) * n);
	};
	const pick = (xs) => xs[next(xs.length)];
	const chain = pick([['dom', 'a', 'z'], ['a', 'dom', 'z'], ['a', 'z', 'dom'], ['z', 'a', 'dom']]);
	let count = 0;
	const text = () => String.fromCharCode(97 + next(26)) + next(10);
	const nodes = (depth, level, items) => Array.from({ length: 1 + next(3) }, () => node(depth, level, items));
	const node = (depth, level, items) => {
		const k = depth <= 0 ? next(3) : next(12);
		if (k < 1) return text();
		if (k < 3) return v(items.length && next(3) ? pick(items) : 's');
		if (k < 5) return el('div', ...nodes(depth - 1, level, items));
		if (k < 8 && level < 2) return comp('C' + count++, chain[level + 1], text(), ...items.map(v), ...nodes(depth - 1, level + 1, items));
		if (k < 9) return when(pick(['b', 'c']), nodes(depth - 1, level, items), next(2) ? nodes(depth - 1, level, items) : []);
		const [list, item] = items.includes('i') ? ['k', 'j'] : ['l', 'i'];
		if (items.includes(item)) return el('u', ...nodes(depth - 1, level, items));
		return each(list, item, ...nodes(depth - 1, level, [...items, item]));
	};
	const list = () => {
		const xs = ['m', 'n', 'o', 'p'].filter(() => next(4));
		for (let i = xs.length - 1; i > 0; i--) {
			const j = next(i + 1);
			[xs[i], xs[j]] = [xs[j], xs[i]];
		}
		return xs;
	};
	const value = { s: text, b: () => !!next(2), c: () => !!next(2), l: list, k: list };
	const values = (all) => Object.fromEntries(Object.entries(value).filter(() => all || next(2)).map(([x, f]) => [x, f()]));
	return { kind: 'shared', host: chain[0], guests: chain.slice(1), root: comp('Root', chain[0], ...nodes(4, 0, [])), state: values(true), steps: Array.from({ length: 4 }, () => ({ l: list(), ...values(false) })) };
}

const sharedInput = (c) => ({
	kind: 'shared',
	template: plain(c.root, 'shared'),
	mount: RENDERERS[c.host],
	boxes: c.guests.length,
	named: c.guests.map((g, i) => [RENDERERS[g], i]),
	fuel: 8,
	scopes: scopesOf(c)
});
{
	const wanted = Number(option('--runs', '6'));
	if (fuzz) cases.length = 0;
	const seed = Number(option('--seed', '8'));
	// small programs: the time of the model grows with the square of the number of nodes
	const tries = Array.from({ length: wanted * 40 }, (_, i) => random(seed * 100003 + i * 7919)).filter((c) => js(c.root).length > 150 && js(c.root).length < 500);
	const results = model('elements-pkg-' + KEY, tries.map(sharedInput));
	let n = 0;
	for (const [i, c] of tries.entries()) {
		if (n === wanted) break;
		// each container gets several contents, and an update changes the order of its texts
		const full = results[i].some((r) => r.boxes.every((box) => box.length > 1 && js(box).length > 40)) && js(results[i]).length < 6000;
		if (!full) continue;
		n++;
		add('shared', `random-${String(n).padStart(3, '0')}`, NEST, `a random program with shared containers (${n})`, c);
		cases.at(-1).name = `shared-random-${String(n).padStart(3, '0')}`;
	}
	if (n < wanted) throw new Error('too few random programs');
}

/* ------------------------------------------------------------------ hydration, events and objects */

if (!fuzz) {
	const link = (more = {}) => ({ node: ['el', 'link'], box: ['fragment'], old: [], destroy: true, ...more });
	const HYD = ['server.hydrate', 'cross.teardown'];
	add('hydrate', 'between', HYD, 'custom renderer components between, before and after elements of the server and in one of them, with DOM content in them', {
		root: comp(
			'main', 'dom',
			el('p', v('s')), comp('One', 'a', el('box', v('s')), comp('Two', 'dom', el('i', v('s')))), el('div', comp('Three', 'z', 'three', v('s')), el('b', 'x')), el('q')
		),
		state: { s: '1' },
		steps: [{ s: '2' }],
		answers: [link(), link({ old: [['text', 'old']] }), link({ box: ['el', 'box'] })]
	});
	add('hydrate', 'blocks', HYD, 'custom renderer components in blocks and in components of the server content', {
		root: comp(
			'main', 'dom',
			el('p', 'x'),
			when('b', [el('u', v('s')), comp('One', 'a', v('s')), el('b')], [comp('Two', 'z', 'two')]),
			each('l', 'i', el('i', v('i')), comp('Inner', 'dom', el('u', 'inner'), comp('Three', 'a', v('i'), v('s')))),
			el('q')
		),
		state: { s: '1', b: true, l: ['p', 'q'] },
		steps: [{ l: ['q', 'r', 'p'] }, { s: '2', b: false }, { l: [], b: true }],
		answers: Array.from({ length: 8 }, () => link())
	});
	add('hydrate', 'nested', HYD, 'crossings in the content of a crossing that hydration creates, with blocks, are created as by a mount', {
		root: comp('main', 'dom', el('section', el('p', 'x'), comp('One', 'a', when('b', [comp('Two', 'dom', el('p', comp('Three', 'z', v('s'))))], ['no']), each('l', 'i', comp('Four', 'z', v('i'))))), el('q', v('s'))),
		state: { s: '1', b: true, l: ['p', 'q'] },
		steps: [{ b: false, l: ['q', 'p'] }, { b: true, s: '2' }],
		answers: Array.from({ length: 8 }, () => link({ old: [['text', 'old']] }))
	});
	add('hydrate', 'boundary', [...HYD, 'cross.boundary'], 'custom renderer components in a boundary of the server content are created at their positions, and are destroyed when an update of one of them throws', {
		root: comp(
			'main', 'dom',
			el('p', 'x'),
			boundary(['failed', comp('Failed', 'z', v('s'))], el('u', v('s')), comp('One', 'a', el('box', v('s')), comp('Two', 'dom', el('i', oops('b')))), el('b')),
			boundary(['none'], comp('Three', 'z', 'three')),
			el('q', v('s'))
		),
		state: { s: '1', b: false },
		steps: [{ s: '2' }, { b: true }, { s: '3' }],
		answers: Array.from({ length: 4 }, () => link())
	});

	const at = (name, lab, more = {}) => ({ name, lab, ...more });
	const EV = ['cross.dom-container-events'];
	/** `<div onclick onclickcapture><button onclick onscroll></button></div>`: a delegated event and one that is not, in both phases. */
	const inner = (stop) => ['el', { key: 1, attrs: [at('onclick', 11), at('onclickcapture', 12), at('onscroll', 13)] }, [['el', { key: 2, attrs: [at('onclick', 21, stop ? { stop: true } : {}), at('onscroll', 22)] }, []]]];
	const fires = [['fire', 2, 'click', true], ['fire', 1, 'click', true], ['fire', 2, 'scroll', false], ['fire', 9, 'click', true]];
	const user = [['on', 'body', 'click', false, 91], ['on', 'window', 'click', true, 92]];
	add('events', 'detached', EV, 'delegated and other events in DOM content of a custom renderer work in a container that is not in the document, that is put into it, and that is taken out again', {
		content: [inner(false)],
		steps: [...user, ...fires, ['connect', 9, 'body'], ...fires, ['disconnect', 9], ...fires]
	});
	add('events', 'created-later', EV, 'elements that a block creates in a container get events, whether or not the container is in the document at that time', {
		content: [['el', { key: 3, attrs: [at('onclick', 31)] }, [['if', 0, [inner(false)], []]]]],
		steps: [...user, ['set', 0, true], ...fires, ['set', 0, false], ['connect', 9, 'body'], ['set', 0, true], ...fires]
	});
	add('events', 'confined', EV, 'an event in the DOM content of a container does not reach the DOM content around the crossings, and events there do not reach the container; when user code puts the container into the outer content, the event goes through both', {
		outer: ['el', { key: 4, attrs: [at('onclick', 41), at('onclickcapture', 42)] }, [['el', { key: 5, attrs: [at('onclick', 51)] }, []]]],
		content: [inner(false)],
		steps: [...user, ...fires, ['fire', 5, 'click', true], ['connect', 9, 5], ...fires, ['fire', 5, 'click', true]]
	});
	add('events', 'stop', EV, 'stopPropagation in a delegated handler of a container stops the event for the handlers around it', {
		content: [inner(true)],
		steps: [...user, ...fires.slice(0, 2), ['connect', 9, 'body'], ...fires.slice(0, 2)]
	});

	const OBJ = ['interface.operations'];
	add('object', 'content', OBJ, 'a renderer without embed and host renders and updates elements, attributes, events, texts, blocks and components, and only the listed methods are read', {
		root: comp(
			'Root', 'a',
			'x', v('s'),
			rich('box', { u: 'u', w: 'w' }, [['click', false], ['press', true]], v('s'), when('b', [rich('one', { u: 'w' }, []), 'yes'], [el('two', v('s'))])),
			each('l', 'i', comp('Item', 'a', rich('item', { u: 'i' }, [['click', false]], v('i')), when('b', [v('s')])))
		),
		state: { s: '1', u: 'p', w: null, b: false, l: ['p', 'q'] },
		steps: [{ s: '2', u: null, w: 'q' }, { b: true, l: ['q', 'r', 'p'] }, { l: ['r'], b: false, u: 'z' }]
	});
	add('object', 'constructs', OBJ, 'only the listed methods are read, too, for key blocks, snippets, boundaries, dynamic elements and spread attributes', {
		root: comp(
			'Root', 'a',
			wrap('snippet', el('one', v('s')), when('b', [wrap('boundary', 'in', el('two'))])),
			wrap('key', dynamic('box', { u: 'u', w: 'w' }, v('s'), each('l', 'i', v('i')))),
			wrap('boundary', el('three', v('s')), comp('Child', 'a', wrap('snippet', dynamic('four', { u: 'w' }))))
		),
		state: { s: '1', u: 'p', w: null, b: false, l: ['p', 'q'] },
		steps: [{ s: '2', u: null, w: 'q' }, { b: true, l: ['q', 'r', 'p'] }, { s: '3', b: false, w: null, l: [] }]
	});
	add('object', 'empty', OBJ, 'content of a renderer without embed and host that starts and ends empty', {
		root: comp('Root', 'a', when('b', [el('one', comp('Child', 'a', v('s'))), each('l', 'i', v('i'))])),
		state: { s: '1', b: false, l: ['p'] },
		steps: [{ b: true }, { l: ['q', 'p'], s: '2' }, { b: false }]
	});
}

/* ------------------------------------------------------------------ the files of the tests */

/** @type {Record<string, (c: any) => any>} */
const INPUT = {
	shared: sharedInput,
	hydrate: (c) => ({ kind: 'hydrate', template: c.root[3].flatMap((t) => plain(t, 'hydrate')), answers: c.answers, scopes: scopesOf(c) }),
	object: (c) => ({ kind: 'object', template: plain(c.root, 'object'), scopes: scopesOf(c) }),
	events: (c) => ({
		delay: true,
		steps: [['host', 8], ...(c.outer ? [['mount', [c.outer], 8]] : []), ['container', 9], ['mount', c.content, 9], ['flush'], ...c.steps.flatMap((s) => (s[0] === 'fire' ? [[...s, null]] : s[0] === 'set' ? [s, ['flush']] : [s]))]
	})
};

let listed = [];
/** @type {Record<string, (c: any, result: any) => Record<string, string>>} */
const FILES = {
	shared(c, result) {
		const steps = result.map((r, i) => ({
			...(i ? { values: c.steps[i - 1] } : {}),
			view: { target: merge(r.target), boxes: r.boxes.map((box, n) => (c.free?.[i]?.includes(n) ? null : merge(box))) }
		}));
		return {
			'shared.js': SHARED,
			...sources(c.root, 'shared', "\timport { see } from './shared.js';\n\t$effect(() => {\n\t\tstate.version;\n\t\tsee();\n\t});\n"),
			'state.svelte.js': stateFile(c.state),
			'main.svelte.js': `import Root from './Root.svelte';\nimport { set } from './state.svelte.js';\nimport { run } from './shared.js';\n\nexport const test = (assert, flushSync, steps, listed) =>\n\trun(assert, flushSync, Root, { host: '${c.host}', guests: ${js(c.guests)}, set }, steps, listed);\n`,
			'test.js': testFile(c, 'client', ['module', 'flushSync', 'assert'], `module.test(assert, flushSync, ${lines(steps)}, ${js(listed)})`)
		};
	},
	hydrate(c, result) {
		const names = { 0: 'custom', 1: 'custom', dom: 'dom' };
		const kids = (list) => list.map((k) => (typeof k === 'string' ? k : { ...k, ...(k.el ? { r: names[k.r] } : {}), kids: kids(k.kids) }));
		const tree = (list) => kids(merge(list));
		const steps = result.steps.map((s, i) => {
			if (s.error) throw new Error(c.name + ': ' + s.error);
			return { ...(i && c.steps[i - 1] ? { set: c.steps[i - 1] } : {}), log: s.log.map((e) => (e.container ? { ...e, container: tree(e.container) } : e)), tree: tree(s.tree) };
		});
		return {
			'hydrate.js': HYDRATE,
			...sources(c.root, 'hydrate', `\timport { set } from './state.svelte.js';\n\timport { start, run } from './hydrate.js';\n\texport const test = (assert, flushSync, app, target, ...rest) => run(assert, flushSync, app, target, set, ...rest);\n\tstart(${js(c.answers)});\n`),
			'state.svelte.js': stateFile(c.state),
			'test.js': testFile(c, 'hydrate', ['instance', 'target', 'flushSync', 'assert'], `instance.test(assert, flushSync, instance, target, ${js(tree(result.server))}, ${lines(steps)}, ${js(listed)})`)
		};
	},
	events(c, result) {
		if (!result.finished) throw new Error(c.name);
		const fires = result.fires.map((f) => f.seen);
		const steps = c.steps.map((s) => (s[0] === 'fire' ? [...s, fires.shift()] : s[0] === 'set' ? ['set', { ['s' + s[1]]: s[2] }] : s));
		const node = (t) => {
			if (t[0] === 'if') return `{#if state.s${t[1]}}${t[2].map(node).join('')}{/if}`;
			const attrs = t[1].attrs.map((a) => ` ${a.name}={hit(${a.lab}${a.stop ? ', true' : ''})}`).join('');
			return `<${t[1].key === 2 ? 'button' : 'div'} use:key={${t[1].key}}${attrs}>${t[2].map(node).join('')}</${t[1].key === 2 ? 'button' : 'div'}>`;
		};
		const component = (nodes, extra) => `<script>\n${extra}\timport { hit, key } from './events.js';\n\timport { state } from './state.svelte.js';\n</script>\n${nodes}\n`;
		const root = c.outer ? 'Outer' : 'Scene';
		return {
			'events.js': EVENTS,
			'a.js': "import { renderer } from './events.js';\nexport default renderer(9);\n",
			'Scene.svelte': '<svelte:options customRenderer="./a.js" />\n<script>\n\timport Inner from \'./Inner.svelte\';\n</script>\n<scene><Inner /></scene>\n',
			'Inner.svelte': component(c.content.map(node).join(''), ''),
			...(c.outer ? { 'Outer.svelte': component(node([...c.outer.slice(0, 2), [...c.outer[2]]]).replace(/<\/div><\/div>$/, '</div><Scene /></div>'), "\timport Scene from './Scene.svelte';\n") } : {}),
			'state.svelte.js': stateFile({ s0: false }),
			'main.svelte.js': `import Root from './${root}.svelte';\nimport { set } from './state.svelte.js';\nimport { run } from './events.js';\n${c.outer ? '' : "import renderer from './a.js';\n"}\nexport const test = (assert, flushSync, steps, listed) => run(assert, flushSync, Root, ${c.outer ? 'null' : 'renderer'}, set, steps, listed);\n`,
			'test.js': testFile(c, 'client', ['module', 'flushSync', 'assert'], `module.test(assert, flushSync, ${lines(steps)}, ${js(listed)})`)
		};
	},
	object(c, result) {
		const tree = (list) => merge(list).map(function sorted(k) {
			return typeof k === 'string' ? k : [k[0], [...k[1]].sort(), k[2], k[3].map(sorted)];
		});
		const steps = result.steps.map((t, i) => ({ ...(i && c.steps[i - 1] ? { values: c.steps[i - 1] } : i ? { last: true } : {}), tree: tree(t) }));
		return {
			'object.js': OBJECT,
			...sources(c.root, 'object'),
			'state.svelte.js': stateFile(c.state),
			'main.svelte.js': "import Root from './Root.svelte';\nimport { set } from './state.svelte.js';\nimport { run } from './object.js';\n\nexport const test = (assert, flushSync, steps, listed) => run(assert, flushSync, Root, set, steps, listed);\n",
			'test.js': testFile(c, 'client', ['module', 'flushSync', 'assert'], `module.test(assert, flushSync, ${lines(steps)}, ${js(listed)})`)
		};
	}
};

/* ------------------------------------------------------------------ output */

const probe = model('elements-pkg-' + KEY, [{ kind: 'object', template: ['x'], scopes: [{}] }])[0];
listed = probe.listed;
/** @type {Map<string, string>} */
const wanted = new Map();
for (const kind of Object.keys(INPUT)) {
	const list = cases.filter((c) => c.kind === kind);
	const results = model((kind === 'events' ? 'render-pkg-' : 'elements-pkg-') + KEY, list.map(INPUT[kind]));
	for (const [i, c] of list.entries()) {
		for (const [file, text] of Object.entries({ 'record.js': RECORD, ...FILES[kind](c, results[i]) })) wanted.set(path.join(c.name, file), text);
	}
}
const existing = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
const wrong = [...wanted].filter(([f, text]) => !existing.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== text).map(([f]) => f);
const extra = existing.filter((f) => !wanted.has(f));
if (check) {
	for (const f of wrong) console.error(`missing or different: ${f}`);
	for (const f of extra) console.error(`not generated: ${f}`);
	if (wrong.length || extra.length) process.exit(1);
	console.log(`${cases.length} tests are up to date`);
} else {
	for (const f of extra) fs.unlinkSync(path.join(OUT, f));
	for (const f of wrong) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), /** @type {string} */ (wanted.get(f)));
	}
	for (const e of fs.readdirSync(OUT, { withFileTypes: true })) {
		if (e.isDirectory() && fs.readdirSync(path.join(OUT, e.name)).length === 0) fs.rmdirSync(path.join(OUT, e.name));
	}
	console.log(`${cases.length} tests, ${wrong.length} files written, ${extra.length} removed`);
}
