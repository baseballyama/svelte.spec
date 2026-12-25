import { mount } from 'svelte';
import { createRenderer } from 'svelte/renderer';

/** The calls since the last check, and the content of the mounted component. */
let calls = [];
let root;

/** A custom renderer. Its crossings are elements named "crossing", with their `container` and `guest`. */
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

/** Mounts a component into content of `renderer` (null for the DOM). */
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
	const found = [...new Set(actual.split(/\s+/).filter(Boolean))];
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

/** Compares the value of an attribute; `dom`: an attribute of a DOM element. */
function same(assert, actual, wanted, name, where, dom, svg) {
	if (typeof wanted === 'string' && (name === 'class' || name === 'style')) {
		assert.equal(typeof actual, 'string', where + ' is a String');
		if (name === 'class') assert.deepEqual(...tokens(assert, actual, wanted), where);
		else {
			const mask = (ds) => ds.filter(([k]) => !svg || k !== 'display');
			assert.deepEqual(mask(style(actual)), mask(style(wanted)), where);
			// the wrapper in an HTML position: display: contents comes first
			if (wanted.startsWith('display: contents;') && !svg) assert.match(actual, /^\s*display\s*:\s*contents\s*(;|$)/, where);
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
 * @param {any[]} tree a text is a String, an element `[number, renderer, name, attributes, children]`, a
 *   crossing `{ number, guest, children }`
 * @param {{ created: any[], crossed: any[], set: any[], removed: any[] }} expected
 */
export function check(assert, mounted, tree, expected) {
	const svg = (name) => name === '(svg)';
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
	for (const c of expected.created.filter((c) => !c.endsWith('(svg)'))) {
		assert.ok(created.includes(c), 'createElement: ' + c);
		created.splice(created.indexOf(c), 1);
	}
	assert.equal(created.length, expected.created.filter((c) => c.endsWith('(svg)')).length, 'no other element is created: ' + created);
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
