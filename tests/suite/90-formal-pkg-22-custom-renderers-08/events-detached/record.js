import { mount, unmount } from 'svelte';

/** The properties of renderer objects that were read. */
export const reads = new Set();

const isDom = (node) => node instanceof Node;
const childrenOf = (node) => [...(isDom(node) ? node.childNodes : node.children)];

/** A custom renderer whose nodes are objects, without `embed` and `host`. */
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

/** The children of a node without markers, each as `show` gives it; adjacent texts are one. */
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
