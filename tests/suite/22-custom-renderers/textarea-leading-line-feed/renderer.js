// Object-tree renderer used by the conformance tests of chapter 22 (custom renderers).
// Nodes are plain objects. When this renderer's content is rendered inside the DOM (`embed`),
// it is represented there by a `<custom-root>` element whose `__root` property is the container
// fragment. When DOM content is rendered inside this renderer (`host`), it is represented by a
// `<dom-host>` object whose `dom` property is the DOM container.
// `state.trace` records the calls that tests observe (attributes, text, listeners, crossings).

/** @param {Record<string, any>} [options] */
export function createTestRenderer(options = {}) {
	const { embed = true, host = true, tag = 'custom-root', name = 'r' } = options;
	/** number of connections whose `destroy` has not been called yet, and the trace of calls */
	const state = { open: 0, connections: [], trace: [] };
	const trace = (...entry) => state.trace.push(entry.join(' '));

	const renderer = {
		createFragment() {
			return { type: 'fragment', children: [], parent: null };
		},
		createElement(name) {
			trace('createElement', name);
			return { type: 'element', name, attributes: {}, listeners: {}, children: [], parent: null };
		},
		createText(data) {
			return { type: 'text', data, parent: null };
		},
		createComment(data) {
			return { type: 'comment', data, parent: null };
		},
		getNodeType(node) {
			return node.type;
		},
		getText(node) {
			return node.data;
		},
		setText(node, text) {
			trace('setText', JSON.stringify(text));
			node.data = text;
		},
		getAttribute(element, name) {
			return name in element.attributes ? element.attributes[name] : null;
		},
		setAttribute(element, name, value) {
			trace('setAttribute', element.name, name, show(value));
			element.attributes[name] = value;
		},
		removeAttribute(element, name) {
			trace('removeAttribute', element.name, name);
			delete element.attributes[name];
		},
		hasAttribute(element, name) {
			return name in element.attributes;
		},
		getFirstChild(node) {
			return node.children[0] ?? null;
		},
		getLastChild(node) {
			return node.children.at(-1) ?? null;
		},
		getNextSibling(node) {
			const siblings = node.parent ? node.parent.children : [];
			return siblings[siblings.indexOf(node) + 1] ?? null;
		},
		getParent(node) {
			return node.parent;
		},
		insert(parent, node, anchor) {
			const nodes = node.type === 'fragment' ? node.children.splice(0) : [node];
			for (const child of nodes) renderer.remove(child);
			const index = anchor ? parent.children.indexOf(anchor) : parent.children.length;
			if (index === -1) throw new Error('anchor is not a child of parent');
			parent.children.splice(index, 0, ...nodes);
			for (const child of nodes) child.parent = parent;
		},
		remove(node) {
			if (node.parent) {
				node.parent.children.splice(node.parent.children.indexOf(node), 1);
				node.parent = null;
			}
		},
		addEventListener(element, type, handler, options) {
			trace('addEventListener', element.name, type, JSON.stringify(options ?? null));
			(element.listeners[type] ??= []).push({ handler, options });
		},
		removeEventListener(element, type, handler, options) {
			trace('removeEventListener', element.name, type, JSON.stringify(options ?? null));
			element.listeners[type] = (element.listeners[type] ?? []).filter((l) => l.handler !== handler);
		}
	};

	if (embed) {
		renderer.embed = (context) => {
			const container = renderer.createFragment();
			state.open += 1;
			state.connections.push({ kind: 'embed', context, container });
			trace('embed', describe(context.host));
			let node;
			if (context.host === null) {
				node = document.createElement(tag);
				node.__root = container;
			} else {
				node = context.host.createElement('foreign-root');
				node.nested = container;
			}
			return {
				node,
				container,
				destroy: () => {
					trace('destroy embed', node.parentNode ?? node.parent ? 'attached' : 'detached', container.children.length);
					state.open -= 1;
				}
			};
		};
	}

	if (host) {
		renderer.host = (context) => {
			state.open += 1;
			state.connections.push({ kind: 'host', context });
			trace('host', describe(context.guest));
			const node = renderer.createElement(context.guest === null ? 'dom-host' : 'foreign-host');
			let container;
			if (context.guest === null) {
				container = document.createElement('dom-container');
				node.dom = container;
			} else {
				container = context.guest.createFragment();
				node.nested = container;
			}
			return {
				node,
				container,
				destroy: () => {
					trace('destroy host', node.parent ? 'attached' : 'detached', container.childNodes?.length ?? container.children.length);
					state.open -= 1;
				}
			};
		};
	}

	renderer.toString = () => name;

	return { renderer, state };
}

/** @param {any} r */
function describe(r) {
	return r === null ? 'dom' : String(r);
}

const { renderer, state } = createTestRenderer();
export { state };
export default renderer;

/** Clears the state of the default renderer (module state is shared by the modes of a test) and returns it */
export function reset() {
	state.open = 0;
	state.connections.length = 0;
	state.trace.length = 0;
	return state;
}

const escape = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/"/g, '&quot;');

/** How a raw attribute value is shown by `serialize`: strings as they are, other values tagged with their type */
export function show(value) {
	if (typeof value === 'string') return value;
	if (typeof value === 'function') return '[function]';
	if (typeof value === 'object' && value !== null) return '[object ' + JSON.stringify(value) + ']';
	return '[' + typeof value + ' ' + String(value) + ']';
}

/** Serializes an object tree (or a DOM node's children) as HTML-like text; comments are omitted */
export function serialize(node) {
	if (node == null) return '';
	if (typeof node.nodeType === 'number') return serializeDom(node);
	switch (node.type) {
		case 'text':
			return escape(node.data);
		case 'comment':
			return '';
		case 'fragment':
			return node.children.map(serialize).join('');
		case 'element': {
			let attrs = '';
			for (const name of Object.keys(node.attributes).sort()) {
				attrs += ` ${name}="${escape(show(node.attributes[name]))}"`;
			}
			const inner = node.dom
				? serializeDom(node.dom)
				: node.nested
					? serialize(node.nested)
					: node.children.map(serialize).join('');
			return `<${node.name}${attrs}>${inner}</${node.name}>`;
		}
	}
	return '';
}

/** Serializes the children of a DOM node, expanding the object trees of `<custom-root>` elements */
export function serializeDom(dom) {
	let result = '';
	for (const child of dom.childNodes) {
		if (child.nodeType === 3) result += escape(child.data);
		else if (child.nodeType === 1) {
			const tag = child.nodeName.toLowerCase();
			let attrs = '';
			for (const name of child.getAttributeNames().sort()) attrs += ` ${name}="${escape(child.getAttribute(name))}"`;
			const inner = child.__root ? serialize(child.__root) : serializeDom(child);
			result += `<${tag}${attrs}>${inner}</${tag}>`;
		}
	}
	return result;
}

/** All object elements with the given name, in tree order (descending into nested containers) */
export function findAll(node, name, result = []) {
	if (node == null) return result;
	if (typeof node.nodeType === 'number') {
		for (const el of node.querySelectorAll('*')) if (el.__root) findAll(el.__root, name, result);
		return result;
	}
	if (node.type === 'element' && node.name === name) result.push(node);
	if (node.nested) findAll(node.nested, name, result);
	if (node.dom) findAll(node.dom, name, result);
	for (const child of node.children ?? []) findAll(child, name, result);
	return result;
}

export function find(node, name) {
	return findAll(node, name)[0];
}

/** Calls every listener of `type` on an object element, with the given arguments */
export function fire(element, type, ...args) {
	for (const { handler } of [...(element.listeners[type] ?? [])]) handler.apply(element, args);
}

/** The node types of the children of a node, comments shown with their data */
export function types(node) {
	return node.children.map((c) => (c.type === 'comment' ? `comment(${c.data})` : c.type));
}

/** The text nodes of an object tree whose text is empty */
export function emptyTexts(node, result = []) {
	if (node.type === 'text' && node.data === '') result.push(node);
	for (const child of node.children ?? []) emptyTexts(child, result);
	return result;
}
