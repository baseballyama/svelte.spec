import { mount, unmount } from 'svelte';
import { createClassComponent } from 'svelte/legacy';
import { createRenderer } from 'svelte/renderer';

/** The console, the calls of `embed` and `host` since the last check, and all crossings. */
let out = [];
let opened = [];
let crossings = [];
let answers = [];
let calls = 0;

export const log = (value) => void out.push(String(value));
/** The concatenation of two values; undefined counts as the empty String. */
export const cat = (a, b) => (a ?? '') + (b ?? '');

const isDom = (node) => node instanceof Node;
const childrenOf = (node) => [...(isDom(node) ? node.childNodes : node.children)];
const idOf = (renderer) => (renderer === null ? 'dom' : renderer.id);
const same = (list) => list.map((x) => (x === null ? undefined : x));

/** Creates a node of a kind with a renderer (null for the DOM). */
function create(renderer, [type, data]) {
	if (type === 'el') return renderer ? renderer.createElement(data) : document.createElement(data);
	if (type === 'text') return renderer ? renderer.createText(data) : document.createTextNode(data);
	return renderer ? renderer.createFragment() : document.createDocumentFragment();
}
const append = (renderer, parent, node) => (renderer ? renderer.insert(parent, node, null) : parent.append(node));

/** Answers a call of `embed` or `host`. */
function connect(kind, host, guest) {
	const { error, node } = answers[calls++] ?? { node: ['el', 'link'] };
	if (error) throw new Error(error);
	const crossing = { guest, node: create(host, node), container: create(guest, ['fragment']) };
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
		// an implementation may add delegated listeners to the target of `new` (Annex E)
		createFragment: () => node('fragment', { children: [], addEventListener() {}, removeEventListener() {} }),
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

/** The children of a node without markers: texts, elements with their renderer, and crossings. */
function view(parent) {
	const result = [];
	for (const node of childrenOf(parent)) {
		const crossing = crossings.find((crossing) => crossing.node === node);
		const type = isDom(node) ? { 1: 'element', 3: 'text' }[node.nodeType] : node.type;
		const name = isDom(node) ? node.localName : node.name;
		if (crossing) result.push({ cross: idOf(crossing.guest), in: isDom(node) ? 'dom' : node.id, node: name, kids: view(crossing.container) });
		else if (type === 'element') result.push({ el: name, r: isDom(node) ? 'dom' : node.id, kids: view(node) });
		else if (type === 'text' && node.data !== '') {
			if (typeof result.at(-1) === 'string') result.push(result.pop() + node.data);
			else result.push(node.data);
		}
	}
	return result;
}

/** What the caller does with a root instance, for each kind of instance. */
const apis = {
	mount(app, props, listeners) {
		return {
			exports: app,
			set: (values) => void Object.assign(props, values),
			on(type, fn) {
				(listeners[type] ??= []).push(fn);
				return () => void (listeners[type] = listeners[type].filter((other) => other !== fn));
			},
			destroy: () => void unmount(app)
		};
	},
	instance: (app) => ({ exports: app, set: (values) => app.$set(values), on: (type, fn) => app.$on(type, fn), destroy: () => app.$destroy() })
};

/**
 * One run. `renderers` has the renderers by their names, `propsOf` makes a props object whose properties are state, and `Outer`
 * has, for the renderers that the run needs around it, a component that calls its prop `go`.
 */
export async function run({ assert, flushSync, tick, level }, { Component, renderers, propsOf, Outer = {} }, options, steps, context) {
	out = [];
	opened = [];
	crossings = [];
	answers = options.answers ?? [];
	calls = 0;
	const { entry, ops } = options;
	const from = renderers[options.target];
	const map = options.context && new Map(options.context.map(same));
	const props = Object.fromEntries(options.props.map(same));
	let target = create(from, from ? ['fragment'] : ['el', 'main']);
	let shadow = null;
	const setup = () => {
		append(from, target, create(from, ['text', 'old']));
		const after = options.anchor && create(from, ['text', 'after']);
		if (after) append(from, target, after);
		return { target, ...(after && { anchor: after }), ...(map && { context: map }) };
	};
	let api;
	const start = () => {
		const common = setup();
		if (entry === 'mount') {
			const listeners = {};
			const state = propsOf(props);
			const events = { ping: (event) => (listeners.ping ?? []).slice().forEach((fn) => fn(event)) };
			const app = mount(Component, { ...common, props: state, events, ...(options.renderer && { renderer: renderers[options.renderer] }) });
			api = apis.mount(app, state, listeners);
		} else if (entry === 'create') api = apis.instance(createClassComponent({ component: Component, ...common, props }));
		else if (entry === 'new') api = apis.instance(new Component({ ...common, props }));
	};
	const off = {};
	const doing = {
		read: (name) => log(name + (typeof api.exports[name] === 'function' ? ' is a function' : ' is ' + api.exports[name])),
		call(name) {
			const result = api.exports[name]();
			if (options.gives.includes(name)) log(name + ' gives ' + result);
		},
		set: (values) => api.set(Object.fromEntries(values.map(same))),
		on: (tag, type) => void (off[tag] = api.on(type, (event) => log(tag + ' got ' + event.detail))),
		off: (tag) => off[tag](),
		flush: () => flushSync(),
		destroy() {
			api.destroy();
			flushSync();
		}
	};
	const compare = (step, what, exception) => {
		what = options.what + ', ' + what;
		if (step.code) {
			assert.ok(exception, what + ': an exception');
			if (level !== 'language') assert.match(exception.message, new RegExp(step.code), what + ': the code of the exception');
		} else assert.deepEqual(exception && exception.message, step.error, what + ': the exception');
		assert.deepEqual(out, step.out, what + ': the console');
		assert.deepEqual(opened, step.opened, what + ': the calls of embed and host');
		assert.deepEqual(view(target), step.tree, what + ': the content of the target');
		if (step.shadow) assert.deepEqual(view(shadow), step.shadow, what + ': the content of the shadow root');
		out = [];
		opened = [];
	};
	let outer = null;
	let exception = null;
	try {
		if (entry === 'ce' || entry === 'ce-none') {
			target = document.createElement(options.tag);
			target.append('old');
			Object.assign(target, props);
			shadow = target.shadowRoot;
			assert.equal(shadow === null, entry === 'ce-none', options.what + ': the shadow root');
			document.body.append(target);
			await tick();
			const el = target;
			api = {
				exports: el,
				set: (values) => void Object.assign(el, values),
				destroy: () => el.remove()
			};
		} else if (options.outer) {
			const [name, entries] = options.outer;
			outer = create(renderers[name], ['fragment']);
			// the exception of the call is kept, so that the component around it goes on
			const go = () => {
				try {
					start();
				} catch (error) {
					exception = error;
				}
			};
			mount(Outer[name], { target: outer, props: { go, entries }, ...(renderers[name] && { renderer: renderers[name] }) });
		} else start();
	} catch (error) {
		exception = error;
	}
	if (options.joined) flushSync();
	compare(steps[0], entry, exception);
	if (outer) assert.deepEqual(view(outer), [{ el: 'outer', r: options.outer[0] === 'dom' ? 'dom' : renderers[options.outer[0]].id, kids: ['outer'] }], options.what + ': the component around the call');
	for (const [i, [name, ...rest]] of ops.entries()) {
		if (!steps[i + 1]) break;
		exception = null;
		try {
			doing[name](...rest);
			if (entry.startsWith('ce')) await tick();
			if (options.joined) flushSync();
		} catch (error) {
			exception = error;
		}
		compare(steps[i + 1], [name, ...rest.map((x) => JSON.stringify(x))].join(' '), exception);
	}
	if (map) assert.deepEqual([...map], context.map(same), options.what + ': the Map of the context option');
	if (entry.startsWith('ce')) target.remove();
}
