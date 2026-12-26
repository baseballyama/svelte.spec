import { mount } from 'svelte';
import { createRenderer } from 'svelte/renderer';
const log = [], THIS = null, ARGS = [];

/** The calls of addEventListener and removeEventListener since the last check, and the mounted content. */
let calls = [];
let root;

/** A custom renderer. Its crossings are elements named "crossing", with their `container`. */
export function make(id) {
	const create = (name, rest) => ({ type: 'element', id, name, attributes: {}, children: [], parent: null, ...rest });
	const remove = (node) => {
		if (!node.parent) return;
		node.parent.children.splice(node.parent.children.indexOf(node), 1);
		node.parent = null;
	};
	const connect = (host, container) => {
		let node;
		if (host === null) node = Object.assign(document.createElement('crossing'), { container });
		else node = host.crossing(container);
		return { node, container, destroy() {} };
	};
	const renderer = {
		id,
		crossing: (container) => create('crossing', { container }),
		createFragment: () => ({ type: 'fragment', id, children: [], parent: null }),
		createElement: (name) => create(name),
		createText: (data) => ({ type: 'text', id, data, parent: null }),
		createComment: (data) => ({ type: 'comment', id, data, parent: null }),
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
		addEventListener(element, type, listener, options) {
			calls.push({ op: 'add', id, element, type, listener, options });
		},
		removeEventListener(element, type, listener, options) {
			calls.push({ op: 'remove', id, element, type, listener, options });
		},
		embed: ({ host }) => connect(host, renderer.createFragment()),
		host: () => connect(renderer, document.createElement('dom-container'))
	};
	return createRenderer(renderer);
}

/** Mounts a component into content of `renderer` (null for the DOM). */
export function start(Component, renderer) {
	root = renderer ? renderer.createFragment() : document.createElement('div');
	return mount(Component, renderer ? { target: root, renderer } : { target: root });
}

/** The elements so far by their number in the expected results, and their listeners by the name of the listener. */
const known = new Map();
const listeners = new Map();

/** Calls the listener of the first element, as a renderer could at any time. */
export const fire = () => calls.find((c) => c.op === 'add').listener();
/** Forgets the calls. */
export const forget = () => (calls = []);

/** Whether the options are the expected ones: `{ capture }` for an event attribute, or what `on` was called with. */
function options(assert, actual, wanted, where) {
	if (wanted === undefined || 'attribute' in wanted) assert.equal(!!actual?.capture, wanted?.attribute ?? false, 'the capture option of ' + where);
	else assert.deepEqual(actual, wanted, 'the options of ' + where);
	if (wanted?.attribute) assert.equal(actual.capture, true, 'capture is true: ' + where);
}

/**
 * Compares the elements and the listener calls since the last check with the expected ones.
 * @param {any} assert
 * @param {any[]} tree an element is `[number, renderer, name, ...children]`, a crossing `{ to, number, children }`
 * @param {any[]} expected for each element with listeners `{ element, renderer, calls, attached }`: the calls
 *   `[op, type, options, listener]`, and the attached listeners `[listener, handler, error]`
 */
export function check(assert, tree, expected) {
	const compare = (parent, wanted, where) => {
		const nodes = [...(parent.childNodes ?? parent.children)].filter((n) => n.nodeType === 1 || n.type === 'element');
		const name = (n) => (n.container ? 'crossing' : (n.name ?? n.nodeName.toLowerCase()));
		assert.deepEqual(nodes.map(name), wanted.map((w) => (Array.isArray(w) ? w[2] : 'crossing')), 'the elements in ' + where);
		wanted.forEach((w, i) => {
			const node = nodes[i];
			const [number, id, label, ...children] = Array.isArray(w) ? w : [w.number, null, 'crossing', ...w.children];
			if (known.has(number)) assert.ok(known.get(number) === node, label + ' is the same node as before');
			else assert.ok(![...known.values()].includes(node), label + ' is a new node');
			known.set(number, node);
			if (Array.isArray(w) && id !== 'dom') assert.equal(node.id, id, 'the renderer of ' + label);
			compare(node.container ?? node, children, label);
		});
	};
	compare(root, tree, 'the root');
	const left = [...calls];
	const take = (test) => {
		const i = left.findIndex(test);
		return i === -1 ? undefined : left.splice(i, 1)[0];
	};
	for (const e of expected) {
		const element = known.get(e.element);
		const label = '<' + element.name + '>';
		for (const [op, type, opts, id] of e.calls) {
			const where = op + 'EventListener of ' + label + ' for ' + JSON.stringify(type);
			// the calls for event attributes come in any order, also relative to those of on(), which are in order
			const attribute = id.startsWith('attribute');
			const name = e.element + ' ' + id;
			const call = attribute
				? take((c) => c.element === element && c.op === op && c.type === type && !!c.options?.capture === opts.attribute && (op === 'add' || c.listener === listeners.get(name)))
				: take((c) => c.element === element);
			assert.ok(call, where);
			assert.deepEqual([call.op, call.type, call.id], [op, type, e.renderer], where + ' on the renderer ' + e.renderer);
			options(assert, call.options, opts, where);
			if (op === 'add') {
				assert.equal(typeof call.listener, 'function', where + ': a function');
				assert.ok(![...listeners.values()].includes(call.listener), where + ': a function of its own');
				listeners.set(name, call.listener);
			} else assert.ok(call.listener === listeners.get(name), where + ' has the listener that was added');
		}
	}
	assert.deepEqual(left.map((c) => c.op + ' ' + c.element.name + ' ' + c.type), [], 'no other call');
	calls = [];
	for (const e of expected) {
		for (const [id, handler, error] of e.attached) {
			const where = 'the listener ' + id + ' of <' + known.get(e.element).name + '>';
			log.length = 0;
			let thrown = null;
			try {
				listeners.get(e.element + ' ' + id).apply(THIS, ARGS);
			} catch (e) {
				thrown = e instanceof TypeError ? 'TypeError' : e;
			}
			assert.equal(thrown, error, 'the exception of ' + where);
			assert.deepEqual(log.map((c) => c[0]), handler === null ? [] : [handler], 'the handler of ' + where);
			for (const [, self, args] of log) {
				assert.ok(self === THIS, 'the this value of ' + where);
				assert.equal(args.length, ARGS.length, 'the number of arguments of ' + where);
				args.forEach((x, i) => assert.ok(x === ARGS[i], 'argument ' + i + ' of ' + where));
			}
		}
	}
}
