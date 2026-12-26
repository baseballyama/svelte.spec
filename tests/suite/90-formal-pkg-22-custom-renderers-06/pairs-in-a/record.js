import { mount } from 'svelte';
import { createRenderer } from 'svelte/renderer';

/** The calls of `embed` and `host` and the starts of components and snippets, since the last check. */
let log = [];
/** The crossings that are not destroyed, and the answers to the next calls. */
const live = new Set();
let answers = [];
export const answer = (list) => (answers = [...list]);
export const enter = (what) => void log.push({ enter: what });
/** The `onerror` function of the boundary with this name. */
export const handled = (name) => (error) => void log.push({ handled: name, error: errorOf(error) });
const CODES = ['renderer_cannot_cross', 'snippet_renderer_mismatch', 'invalid_snippet_in_custom_renderer'];
/** An exception as the tests write it: its code, or its message (`TypeError` for every such exception). */
function errorOf(error) {
	const code = CODES.find((c) => error.message.includes(c));
	return code ? { code } : { message: error.name === 'TypeError' ? 'TypeError' : error.message };
}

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

/** Records a call, and answers it with a connection or an exception. */
function connect(method, self, context, host, guest) {
	const { parent, anchor } = context;
	log.push({
		call: method,
		this: self?.id,
		args: Object.entries(context).map(([key, value]) => [key, key === 'host' || key === 'guest' ? idOf(value) : null]),
		parent: parent && (kind(parent)[0] === 'el' ? kind(parent)[1] : null),
		anchor: !!parent && parentOf(anchor) === parent && childrenOf(parent).includes(anchor)
	});
	const { error, node, box } = answers.shift() ?? { node: ['el', 'link'], box: ['fragment'] };
	if (error) throw new Error(error);
	const connection = { container: create(guest, box), destroy: () => live.delete(crossing) };
	// null, or no property
	if (node !== 'absent') connection.node = node && create(host, node);
	const crossing = { host, guest, anchor, node: connection.node, container: connection.container };
	live.add(crossing);
	return connection;
}

/** A custom renderer whose nodes are objects that know the renderer. */
export function make(id, embed, host) {
	const node = (type, rest) => ({ id, type, parent: null, ...rest });
	const remove = (node) => {
		if (!node.parent) return;
		node.parent.children.splice(node.parent.children.indexOf(node), 1);
		node.parent = null;
	};
	const renderer = {
		id,
		createFragment: () => node('fragment', { children: [] }),
		createElement: (name) => node('element', { name, attributes: {}, children: [] }),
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
			if (node.id !== id || parent.id !== id) throw new Error('a node of another renderer');
			// find the marker that replaces the node of a connection: the node inserted before the anchor of the
			// crossing, which in the DOM is before the anchor when the container gets its first node
			for (const crossing of live) {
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
	// the methods use `this`, which has to be the renderer
	if (embed) {
		renderer.embed = function (context) {
			return connect('embed', this, context, context.host, renderer);
		};
	}
	if (host) {
		renderer.host = function (context) {
			return connect('host', this, context, renderer, context.guest);
		};
	}
	return createRenderer(renderer);
}

let target;
let exception;
/** The length of the log when the step returned or threw, before the flush; and whether it threw then. */
let before;
let atOnce;
/** Runs a step; its exception can come at once or in the flush. */
export function step(flushSync, run) {
	exception = null;
	atOnce = false;
	try {
		try {
			run();
		} catch (error) {
			atOnce = true;
			throw error;
		} finally {
			before = log.length;
		}
		flushSync();
	} catch (error) {
		exception = error;
	}
}
/** Mounts a component after a text, into content of `renderer` (null for the DOM). */
export function start(Component, renderer) {
	target = create(renderer, renderer ? ['fragment'] : ['el', 'main']);
	const old = create(renderer, ['text', 'old']);
	if (renderer) renderer.insert(target, old, null);
	else target.append(old);
	mount(Component, renderer ? { target, renderer } : { target });
}

/** The content of a node, without markers: texts, elements with their renderer, and crossings. */
function view(assert, parent) {
	const crossings = new Map();
	for (const crossing of live) {
		if (crossing.node) crossings.set(crossing.node, crossing);
	}
	const list = (nodes) => {
		const out = [];
		for (const node of nodes) {
			const crossing = crossings.get(node);
			const [type, name] = kind(node);
			if (crossing) {
				const content = childrenOf(crossing.container);
				const marker = crossing.guest === null ? 'text' : 'comment';
				assert.deepEqual([kind(content[0])[0], kind(content.at(-1))[0]], [marker, marker], 'the markers in a container');
				out.push({ cross: idOf(crossing.guest), host: idOf(crossing.host), node: kind(node), kids: list(content) });
			} else if (type === 'el') out.push({ el: name, r: isDom(node) ? 'dom' : node.id, kids: list(childrenOf(node)) });
			else if (type === 'text' && name !== '') {
				if (typeof out.at(-1) === 'string') out.push(out.pop() + name);
				else out.push(name);
			}
		}
		return out;
	};
	return list(childrenOf(parent));
}

const sorted = (list) => list.map(({ enter, call, this: self, args, parent, anchor, handled, error }) => JSON.stringify([enter, call, self, args, parent, anchor, handled, error])).sort();

/** Compares the calls and starts. */
function compare(assert, wanted, unordered) {
	// where the parent of a crossing outside an element is, is implementation-defined
	const parents = wanted.filter((entry) => entry.call).map((entry) => entry.parent);
	const actual = log.map((entry) => ({ ...entry }));
	let n = 0;
	for (const entry of actual) if (entry.call && (unordered || parents[n++] === null)) entry.parent = null;
	const expected = wanted.map((entry) => (entry.call && unordered ? { ...entry, parent: null } : entry));
	if (unordered) assert.deepEqual(sorted(actual), sorted(expected), 'the calls and starts, in any order');
	else assert.deepEqual(actual, expected, 'the calls and starts');
}

/**
 * Compares a step with the expected results.
 * @param {any} assert
 * @param {any} expected `error`: the code or the message of the exception; `log`: the calls and starts, where
 *   `parent` is only given for content directly in an element; `tree`: the content of the target;
 *   `unordered`: the order of the log is not compared; `sync`: the calls, the starts and the exception come
 *   before `mount` returns; without `log` only the exception is compared
 */
export function check(assert, { error, log: wanted, tree, unordered, sync }) {
	assert.deepEqual(exception && errorOf(exception), error, 'the exception: ' + exception);
	if (sync) {
		assert.equal(before, log.length, 'the calls and starts that come before mount returns');
		assert.equal(atOnce, error !== null, 'mount throws');
	}
	if (wanted) compare(assert, wanted, unordered);
	log = [];
	if (tree) assert.deepEqual(view(assert, target), tree, 'the content of the target');
	// the DOM is current again: a DOM component is mounted without a crossing
	const probe = document.createElement('div');
	mount(Probe, { target: probe });
	assert.equal(probe.textContent, 'probe', 'the current renderer after the step');
	assert.deepEqual(log, [], 'the current renderer after the step');
}
import Probe from './Probe.svelte';
