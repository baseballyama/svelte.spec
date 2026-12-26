import { make, observed, append, view, unmount, checkReads } from './record.js';

let answers = [];
let calls = 0;
let log = [];
const crossings = [];
const ids = new Map([[null, 'dom']]);

const create = (renderer, [type, data]) => {
	if (type === 'el') return renderer ? renderer.createElement(data) : document.createElement(data);
	if (type === 'text') return renderer ? renderer.createText(data) : document.createTextNode(data);
	return renderer ? renderer.createFragment() : document.createDocumentFragment();
};
const parentOf = (node) => (node instanceof Node ? node.parentNode : node.parent);

/** Whether a node is in the target: the way up from a container goes on at the node of its crossing. */
function attached(node) {
	for (;;) {
		const up = parentOf(node) ?? crossings.find((crossing) => crossing.container === node)?.node;
		if (!up) return node === document.documentElement || node === document;
		node = up;
	}
}
const kinds = (node) => ['el', node instanceof Node ? node.localName : node.name];
const tree = (parent) =>
	view(parent, (node, name, kids) => {
		const n = crossings.findIndex((crossing) => crossing.node === node);
		if (n !== -1) return { cross: ids.get(crossings[n].guest), n, node: kinds(node), kids: kids(crossings[n].container) };
		return { el: name, r: node instanceof Node ? 'dom' : 'custom', kids: kids() };
	});

function connect(host, guest) {
	const { node, box, old } = answers[calls++];
	const crossing = { guest, node: create(host, node), container: create(guest, box) };
	for (const kind of old) append(guest, crossing.container, create(guest, kind));
	const n = crossings.push(crossing) - 1;
	log.push({ open: n, host: ids.get(host), guest: ids.get(guest) });
	const { container } = crossing;
	return {
		node: crossing.node,
		container,
		destroy: () => void log.push({ destroy: n, container: tree(container), nodes: [...(container.childNodes ?? container.children)].length, attached: attached(crossing.node) })
	};
}
function renderer(id) {
	const base = make();
	const it = observed(base);
	ids.set(it, id);
	base.embed = ({ host }) => connect(host, it);
	base.host = ({ guest }) => connect(it, guest);
	return it;
}
export const a = renderer(0);
export const z = renderer(1);

/** Throws while `value` is true. */
export const oops = (value) => {
	if (value) throw new Error('oops');
	return '';
};

let before;
/** All elements and texts below a node, in document order, without those of crossings. */
const nodesOf = (parent) =>
	[...parent.childNodes].flatMap((node) =>
		node.nodeType === 8 || crossings.some((crossing) => crossing.node === node) || (node.nodeType === 3 && node.data === '') ? [] : [node, ...nodesOf(node)]
	);
/** Called when the root component starts: the target has the content of the server. */
export function start(list) {
	answers = list;
	const target = document.querySelector('main');
	before = { nodes: nodesOf(target), tree: tree(target) };
}

/** Compares the hydrated content, each update and the unmount with the model. */
export function run(assert, flushSync, app, target, set, server, steps, listed) {
	assert.deepEqual(before.tree, server, 'the content of the server');
	assert.deepEqual(nodesOf(target).length, before.nodes.length, 'the nodes outside crossings');
	nodesOf(target).forEach((node, i) => assert.ok(node === before.nodes[i], 'the node ' + i + ' of the server is hydrated'));
	for (const [i, step] of steps.entries()) {
		const what = i === 0 ? 'hydrate' : step.set ? 'set ' + JSON.stringify(step.set) : 'unmount';
		if (step.set) set(step.set);
		else if (i) unmount(app);
		flushSync();
		// whether an update creates or destroys first is not specified
		for (const kind of ['open', 'destroy']) {
			const of = (list) => list.filter((entry) => kind in entry);
			assert.deepEqual(of(log), of(step.log), what + ': the entries ' + kind);
		}
		assert.deepEqual(tree(target), step.tree, what + ': the content of the target');
		log = [];
	}
	checkReads(assert, listed);
}
