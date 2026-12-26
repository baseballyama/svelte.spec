import { mount, unmount } from 'svelte';
import { createRenderer } from 'svelte/renderer';

/** The crossings, the calls of `destroy` and the calls of `onerror` since the last check. */
let log = [];
/** All crossings, and the answers to the calls of `embed` and `host`. */
const crossings = [];
let answers = [];
let calls = 0;

/** The value of an expression tag that throws when `now` is true. */
export function oops(now, message) {
	if (now) throw new Error(message);
	return '';
}
export const caught = (error) => void log.push({ onerror: error.message });

const isDom = (node) => node instanceof Node;
const parentOf = (node) => (isDom(node) ? node.parentNode : node.parent);
const childrenOf = (node) => [...(isDom(node) ? node.childNodes : node.children)];
/** A node as `['el', name]`, `['text', data]` or `['comment']`. */
function kind(node) {
	const type = isDom(node) ? { 1: 'element', 3: 'text', 8: 'comment' }[node.nodeType] : node.type;
	if (type === 'element') return ['el', isDom(node) ? node.localName : node.name];
	return type === 'text' ? ['text', node.data] : [type];
}
const idOf = (renderer) => (renderer === null ? 'dom' : renderer.id);

/** Creates a node of a kind with a renderer (null for the DOM). */
function create(renderer, [type, data]) {
	if (type === 'el') return renderer ? renderer.createElement(data) : document.createElement(data);
	if (type === 'text') return renderer ? renderer.createText(data) : document.createTextNode(data);
	return renderer ? renderer.createFragment() : document.createDocumentFragment();
}
const append = (renderer, parent, node) => (renderer ? renderer.insert(parent, node, null) : parent.append(node));

/** Whether a node is in the target: the way up from a container goes on at the node of its crossing. */
function attached(node) {
	for (;;) {
		const crossing = crossings.find((crossing) => crossing.container === node);
		const up = parentOf(node) ?? crossing?.node;
		if (!up) return node === target;
		node = up;
	}
}

/** Answers a call of `embed` or `host` with a connection or an exception. */
function connect(anchor, host, guest) {
	const { error, node, box, old, destroy } = answers[calls++] ?? { node: ['el', 'link'], box: ['fragment'], old: [], destroy: true };
	if (error) throw new Error(error);
	const crossing = { host, guest, anchor, node: node && create(host, node), container: create(guest, box) };
	for (const kind of old) append(guest, crossing.container, create(guest, kind));
	const n = crossings.push(crossing) - 1;
	log.push({ guest: idOf(guest), host: idOf(host), open: n });
	const connection = { node: crossing.node, container: crossing.container };
	if (destroy) {
		connection.destroy = () => {
			const { container } = crossing;
			log.push({ attached: attached(crossing.node), container: view(container), destroy: n, nodes: childrenOf(container).length });
		};
	}
	return connection;
}

/** A custom renderer whose nodes are objects that know the renderer. */
export function make(id, embed, host) {
	const node = (type, rest) => ({ id, type, parent: null, ...rest });
	/** The renderer gets its own nodes only. */
	const own = (node) => {
		if (node.id !== id) throw new Error('a node of another renderer');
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
			// find the marker that replaces the node of a connection: the node inserted before the anchor of the
			// crossing, which in the DOM is before the anchor when the container gets its first node
			for (const crossing of crossings) {
				if (crossing.node) continue;
				if (crossing.host === null && crossing.container === parent) crossing.node = crossing.anchor.previousSibling;
				else if (crossing.host === renderer && crossing.anchor === anchor) crossing.node = node;
			}
			const nodes = node.type === 'fragment' ? node.children.slice() : [node];
			for (const child of nodes) remove(child);
			const index = anchor ? parent.children.indexOf(anchor) : parent.children.length;
			if (index === -1) throw new Error('anchor is not a child of parent');
			parent.children.splice(index, 0, ...nodes);
			for (const child of nodes) child.parent = parent;
		},
		remove,
		addEventListener() {},
		removeEventListener() {}
	};
	if (embed) renderer.embed = ({ host, anchor }) => connect(anchor, host, renderer);
	if (host) renderer.host = ({ guest, anchor }) => connect(anchor, renderer, guest);
	return createRenderer(renderer);
}

let target;

/** The children of a node without markers: texts, elements with their renderer, and crossings with their number. */
function view(parent) {
	const out = [];
	for (const node of childrenOf(parent)) {
		const n = crossings.findIndex((crossing) => crossing.node === node);
		const [type, name] = kind(node);
		if (n !== -1) out.push({ cross: idOf(crossings[n].guest), n, node: kind(node), kids: view(crossings[n].container) });
		else if (type === 'el') out.push({ el: name, r: isDom(node) ? 'dom' : node.id, kids: view(node) });
		else if (type === 'text' && name !== '') {
			if (typeof out.at(-1) === 'string') out.push(out.pop() + name);
			else out.push(name);
		}
	}
	return out;
}

const only = (list, key) => list.filter((entry) => key in entry);
const byNumber = (list) => only(list, 'destroy').sort((x, y) => x.destroy - y.destroy);

/**
 * Mounts a component with `renderer` (null for the DOM) into a target that has the text `old`, and with `anchor`
 * the text `after`, which is the anchor. Then runs the steps, the last of which is the unmount, and compares each with
 * the results of the model.
 */
export async function run(assert, flushSync, Component, { renderer, anchor, answers: list, set }, steps) {
	answers = list;
	target = create(renderer, renderer ? ['fragment'] : ['el', 'main']);
	append(renderer, target, create(renderer, ['text', 'old']));
	const after = anchor && create(renderer, ['text', 'after']);
	if (after) append(renderer, target, after);
	let app;
	for (const [i, step] of steps.entries()) {
		const what = i === 0 ? 'mount' : step.set ? 'set ' + JSON.stringify(step.set) : 'unmount';
		let exception = null;
		try {
			if (i === 0) app = mount(Component, { target, ...(renderer && { renderer }), ...(after && { anchor: after }) });
			else if (step.set) set(step.set);
			else unmount(app);
			flushSync();
			if (step.settle) {
				await new Promise((fulfil) => setTimeout(fulfil));
				flushSync();
			}
		} catch (error) {
			exception = error;
		}
		assert.deepEqual(exception && exception.message, step.error, what + ': the exception');
		// whether an update creates or destroys first is not specified
		for (const key of ['open', 'onerror']) assert.deepEqual(only(log, key), only(step.log, key), what + ': the entries ' + key);
		assert.deepEqual(byNumber(log), byNumber(step.log), what + ': the calls of destroy');
		if (!step.unordered) assert.deepEqual(only(log, 'destroy'), only(step.log, 'destroy'), what + ': the order of the calls of destroy');
		assert.deepEqual(view(target), step.tree, what + ': the content of the target');
		log = [];
	}
}
