import { createRenderer } from 'svelte/renderer';
import { fn } from './values.js';

/** The calls since the last `check`, and the container of the component. */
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
 * @param {any[]} tree a text is a String, a comment `{ comment }`, an element `[number, name, attributes, children]`
 * @param {{ created: string[], comments: string[], set: any[], removed: any[] }} expected
 */
export function check(assert, elements, tree, expected) {
	const known = new Set(elements.values());
	// an attribute without a value is '' or true
	const value = (actual, wanted) => (wanted === '(bare)' && (actual === '' || actual === true) ? wanted : actual);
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
				if (attributes[key] !== '(bare)') assert.equal(typeof nodes[i].attributes[key], typeof attributes[key]);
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
		assert.ok(wanted === '(bare)' || typeof actual === typeof wanted, 'the type of ' + name);
		same(actual, wanted, name);
	}
	for (const [number, name] of expected.removed) {
		assert.ok(made('remove', number, name).length > 0, 'removeAttribute for ' + name);
		assert.equal(made('set', number, name).length, 0, 'no setAttribute for ' + name);
	}
	for (const call of calls) if (call.op === 'set') assert.ok(call.value != null, 'setAttribute with a nullish value for ' + call.name);
	calls = [];
}
