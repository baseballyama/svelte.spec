import { createRenderer } from 'svelte/renderer';

/** The containers of the connections in the DOM, in the order of their creation. */
export const roots = [];

const remove = (node) => {
	if (!node.parent) return;
	node.parent.children.splice(node.parent.children.indexOf(node), 1);
	node.parent = null;
};

const renderer = {
	createFragment: () => ({ type: 'fragment', children: [], parent: null }),
	createElement: (name) => ({ type: 'element', name, attributes: {}, children: [], parent: null }),
	createText: (data) => ({ type: 'text', data, parent: null }),
	createComment: (data) => ({ type: 'comment', data, parent: null }),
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
	addEventListener() {},
	removeEventListener() {},
	embed() {
		const container = renderer.createFragment();
		roots.push(container);
		return { node: document.createElement('crossing-point'), container, destroy() {} };
	},
	host() {
		const node = renderer.createElement('crossing');
		return { node, container: document.createElement('div'), destroy() {} };
	}
};

/** The children of a node without comments: a text is a String, an element [name, attributes, children]. */
export const show = (node) =>
	node.children
		.filter((child) => child.type !== 'comment')
		.map((child) => (child.type === 'text' ? child.data : [child.name, child.attributes, show(child)]));

export default createRenderer(renderer);
