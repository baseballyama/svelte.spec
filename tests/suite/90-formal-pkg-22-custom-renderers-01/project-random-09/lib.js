// The renderers of the generated tests: object trees whose elements record the renderer that made them.

export function makeRenderer(id, { embed = true, host = true } = {}) {
	const r = {
		id,
		createFragment: () => ({ type: 'fragment', children: [], parent: null }),
		createElement: (name) => ({ type: 'element', maker: id, name, attributes: {}, children: [], parent: null }),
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
			for (const child of nodes) r.remove(child);
			const index = anchor ? parent.children.indexOf(anchor) : parent.children.length;
			if (index === -1) throw new Error('anchor is not a child of parent');
			parent.children.splice(index, 0, ...nodes);
			for (const child of nodes) child.parent = parent;
		},
		remove(node) {
			if (!node.parent) return;
			node.parent.children.splice(node.parent.children.indexOf(node), 1);
			node.parent = null;
		},
		addEventListener() {},
		removeEventListener() {}
	};
	if (embed) {
		r.embed = ({ host }) => {
			const container = r.createFragment();
			const node = host === null ? document.createElement('crossing-point') : host.createElement('crossing');
			node.crossing = { label: 'embed ' + id, container };
			return { node, container, destroy() {} };
		};
	}
	if (host) {
		r.host = ({ guest }) => {
			const node = r.createElement('crossing');
			const container = guest === null ? document.createElement('div') : guest.createFragment();
			node.crossing = { label: 'host ' + (guest === null ? 'dom' : guest.id), container };
			return { node, container, destroy() {} };
		};
	}
	return r;
}

/**
 * The children of a DOM node or an object node: `<name>` is an element of the DOM, `<1:name>` an
 * element made by the renderer 1, `{embed 1|...}` and `{host dom|...}` the content of a crossing.
 */
export function show(node) {
	return [...(node.childNodes ?? node.children)].map(showNode).join('');
}

function showNode(node) {
	if (node.crossing) return `{${node.crossing.label}|${show(node.crossing.container)}}`;
	if (node.nodeType !== undefined) {
		if (node.nodeType === 3) return node.data;
		if (node.nodeType !== 1) return '';
		const name = node.localName;
		return `<${name}>${show(node)}</${name}>`;
	}
	if (node.type === 'text') return node.data;
	if (node.type !== 'element') return '';
	return `<${node.maker}:${node.name}>${show(node)}</${node.maker}:${node.name}>`;
}
