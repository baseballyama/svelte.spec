import { mount, unmount } from 'svelte';
import { createRenderer } from 'svelte/renderer';

/** The console and the calls of `embed` and `host` since the last check, all crossings, and for the nodes the functions that got them. */
let out = [];
let opened = [];
let crossings = [];
let called = new Map();
let promises = [];

const show = (value) => (typeof value === 'object' && value !== null ? 'object' : String(value));
export const log = (...values) => void out.push(values.map(show).join(' '));

function call(name, node, value) {
	log(name, 'on', isDom(node) ? node.localName : node.name, value);
	called.set(node, [...(called.get(node) ?? []), name].sort());
}
/** An action that logs. */
export const action = (name) => (node, value) => {
	call(name, node, value);
	return { update: (value) => log(name, 'update', value), destroy: () => log(name, 'destroy') };
};
/** An attachment that logs. */
export const attachment = (name, value) => (node) => {
	call(name, node, value);
	return () => log(name, 'off', value);
};
/** The promise of a call number `j` with an argument, which the test settles. */
export const ask = (j, request) => new Promise((resolve) => promises.push({ key: j + ':' + request, resolve }));

const isDom = (node) => node instanceof Node;
const childrenOf = (node) => [...(isDom(node) ? node.childNodes : node.children)];
const idOf = (renderer) => (renderer === null ? 'dom' : renderer.id);

/** Creates a node of a kind with a renderer (null for the DOM). */
function create(renderer, [type, data]) {
	if (type === 'el') return renderer ? renderer.createElement(data) : document.createElement(data);
	if (type === 'text') return renderer ? renderer.createText(data) : document.createTextNode(data);
	return renderer ? renderer.createFragment() : document.createDocumentFragment();
}
const append = (renderer, parent, node) => (renderer ? renderer.insert(parent, node, null) : parent.append(node));

/** Answers a call of `embed` or `host`. */
function connect(kind, host, guest) {
	const crossing = { guest, node: create(host, ['el', 'link']), container: create(guest, ['fragment']) };
	crossings.push(crossing);
	opened.push([kind, idOf(host), idOf(guest)]);
	return { node: crossing.node, container: crossing.container, destroy() {} };
}

/** A custom renderer whose nodes are objects that know the renderer. */
export function make(id, embed, host) {
	const node = (type, rest) => ({ id, type, parent: null, ...rest });
	/** The renderer gets its own nodes only. */
	const own = (node) => {
		if (node?.id !== id) throw new Error('foreign');
		return node;
	};
	const remove = (node) => {
		if (!own(node).parent) return;
		node.parent.children.splice(node.parent.children.indexOf(node), 1);
		node.parent = null;
	};
	const renderer = {
		id,
		createFragment: () => node('fragment', { children: [] }),
		createElement: (name) => node('element', { name, attributes: {}, children: [] }),
		createText: (data) => node('text', { data }),
		createComment: (data) => node('comment', { data }),
		getNodeType: (node) => own(node).type,
		getText: (node) => own(node).data,
		setText(node, text) {
			own(node).data = text;
		},
		getAttribute: (element, name) => own(element).attributes[name] ?? null,
		setAttribute(element, name, value) {
			own(element).attributes[name] = value;
		},
		removeAttribute(element, name) {
			delete own(element).attributes[name];
		},
		hasAttribute: (element, name) => name in own(element).attributes,
		getFirstChild: (node) => own(node).children[0] ?? null,
		getLastChild: (node) => own(node).children.at(-1) ?? null,
		getNextSibling(node) {
			const siblings = own(node).parent?.children ?? [];
			return siblings[siblings.indexOf(node) + 1] ?? null;
		},
		getParent: (node) => own(node).parent,
		insert(parent, node, anchor) {
			own(node);
			own(parent);
			const nodes = node.type === 'fragment' ? node.children.slice() : [node];
			for (const child of nodes) remove(child);
			const index = anchor ? parent.children.indexOf(own(anchor)) : parent.children.length;
			if (index === -1) throw new Error('anchor is not a child of parent');
			parent.children.splice(index, 0, ...nodes);
			for (const child of nodes) child.parent = parent;
		},
		remove,
		addEventListener() {},
		removeEventListener() {}
	};
	if (embed) {
		renderer.embed = function ({ host }) {
			return connect('embed', host, this);
		};
	}
	if (host) {
		renderer.host = function ({ guest }) {
			return connect('host', this, guest);
		};
	}
	return createRenderer(renderer);
}

/** The children of a node without markers: texts, elements with their renderer, attributes and actions, and crossings. */
function view(parent) {
	const result = [];
	for (const node of childrenOf(parent)) {
		const crossing = crossings.find((crossing) => crossing.node === node);
		const type = isDom(node) ? { 1: 'element', 3: 'text' }[node.nodeType] : node.type;
		if (crossing) result.push({ cross: idOf(crossing.guest), in: isDom(node) ? 'dom' : node.id, kids: view(crossing.container) });
		else if (type === 'element') {
			const atts = isDom(node) ? Object.fromEntries([...node.attributes].map((a) => [a.name, a.value])) : node.attributes;
			result.push({
				el: isDom(node) ? node.localName : node.name,
				r: isDom(node) ? 'dom' : node.id,
				...(Object.keys(atts).length && { atts: { ...atts } }),
				...(called.has(node) && { called: called.get(node) }),
				kids: view(node)
			});
		} else if (type === 'text' && node.data !== '') {
			if (typeof result.at(-1) === 'string') result.push(result.pop() + node.data);
			else result.push(node.data);
		}
	}
	return result;
}

function start(renderer, anchor) {
	out = [];
	opened = [];
	crossings = [];
	called = new Map();
	promises = [];
	const target = create(renderer, renderer ? ['fragment'] : ['el', 'main']);
	append(renderer, target, create(renderer, ['text', 'old']));
	const after = anchor && create(renderer, ['text', 'after']);
	if (after) append(renderer, target, after);
	return { target, ...(after && { anchor: after }), ...(renderer && { renderer }) };
}

/** Runs a program: mounts it, and does the operations. */
export function run({ assert, flushSync }, Component, renderer, { what, anchor, ops }, steps) {
	const options = start(renderer, anchor);
	const app = mount(Component, options);
	const compare = (step, name) => {
		assert.deepEqual(out, step.out, what + ', ' + name + ': the console');
		assert.deepEqual(opened, step.opened, what + ', ' + name + ': the calls of embed and host');
		assert.deepEqual(view(options.target), step.tree, what + ', ' + name + ': the content of the target');
		out = [];
		opened = [];
	};
	compare(steps[0], 'mount');
	for (const [i, [kind, name]] of ops.entries()) {
		if (kind === 'call') log(name, 'gives', app[name]());
		else if (kind === 'flush') flushSync();
		else unmount(app);
		compare(steps[i + 1], i + 1 + ' ' + kind + ' ' + (name ?? ''));
	}
}

/** Runs a program with `await` expressions. */
export async function runAsync({ assert, tick }, Component, renderer, { what, anchor }, steps) {
	const options = start(renderer, anchor);
	let set;
	const app = mount(Component, { ...options, props: { given: (fn) => (set = fn) } });
	for (const [i, { action, pending, opened: calls, tree }] of steps.entries()) {
		if (action?.update) set(action.update);
		if (action?.resolve) {
			for (const p of promises.filter((p) => p.key === action.resolve[0])) {
				promises.splice(promises.indexOf(p), 1);
				p.resolve(action.resolve[1]);
			}
		}
		await tick();
		await tick();
		const name = what + ', step ' + i + ' ' + JSON.stringify(action);
		assert.deepEqual(view(options.target), tree, name + ': the content of the target');
		for (const key of pending) assert.ok(promises.some((p) => p.key === key), name + ': the promise ' + key);
		if (!calls) continue;
		assert.deepEqual(opened.map(String).sort(), calls, name + ': the calls of embed and host');
		opened = [];
	}
	await unmount(app);
	assert.deepEqual(view(options.target), [anchor ? 'oldafter' : 'old'], what + ': the content of the target after the unmount');
}
