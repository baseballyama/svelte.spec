#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-22-custom-renderers-07 from the Lean
 * model of formal/lean/SvelteElements/Pkg22CustomRenderers07*.lean (Annex D.12): the life of content that
 * several renderers own.
 *
 *   node tools/lean-packages/22-custom-renderers-07.js [--check] [--model <svelte-model>]
 *
 * A test mounts a program, changes its state step by step, and unmounts it. After every step it compares with
 * the model:
 *
 * - the exception of the step;
 * - the crossings that were created, with their numbers, hosts and guests;
 * - the calls of `destroy`, once for each crossing, with what the container holds at that time and whether the node of
 *   the crossing is still in the target, through the containers around it;
 * - the calls of `onerror`;
 * - the tree of the target, with the renderer of every node, and the number of every crossing, which shows that a
 *   moved crossing is the same one.
 *
 * Every operation of a renderer throws when it gets a node of another renderer, and the nodes that were in the target
 * before are part of the tree.
 *
 * An update of the reference creates new content before it destroys the old, the model the other way round, so the
 * order between the two is not compared. Where a boundary handles an exception, the reference destroys the content that
 * threw from the inside out, so the order of the calls of `destroy` is not compared there.
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model. `--fuzz <directory> --runs <n>
 * --seed <s>` writes only random programs, with new seeds, to another directory.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '22-custom-renderers-07';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const args = process.argv.slice(2);
const option = (name, value) => (args.includes(name) ? args[args.indexOf(name) + 1] : value);
const fuzz = option('--fuzz', null);
const OUT = fuzz ? path.resolve(fuzz) : path.join(ROOT, 'tests/suite/90-formal-pkg-' + KEY);
const check = args.includes('--check');
const BIN = path.resolve(option('--model', process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model')));

/** @param {any[]} inputs */
function model(inputs) {
	const res = spawnSync(BIN, ['elements-pkg-' + KEY], { cwd: ROOT, input: JSON.stringify(inputs), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.error ?? ''} ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	const out = JSON.parse(res.stdout);
	inputs.forEach((x, i) => {
		if (!Array.isArray(out[i])) throw new Error(`model: ${JSON.stringify(out[i])} for ${JSON.stringify(x).slice(0, 600)}`);
	});
	return out;
}

/** The renderers of the programs: `[id, embed, host]`. `a` and `z` have the same methods. */
const RENDERERS = { dom: null, a: [0, true, true], z: [1, true, true] };

const RECORD = `import { mount, unmount } from 'svelte';
import { createRenderer } from 'svelte/renderer';

/** The crossings, the calls of \`destroy\` and the calls of \`onerror\` since the last check. */
let log = [];
/** All crossings, and the answers to the calls of \`embed\` and \`host\`. */
const crossings = [];
let answers = [];
let calls = 0;

/** The value of an expression tag that throws when \`now\` is true. */
export function oops(now, message) {
	if (now) throw new Error(message);
	return '';
}
export const caught = (error) => void log.push({ onerror: error.message });

const isDom = (node) => node instanceof Node;
const parentOf = (node) => (isDom(node) ? node.parentNode : node.parent);
const childrenOf = (node) => [...(isDom(node) ? node.childNodes : node.children)];
/** A node as \`['el', name]\`, \`['text', data]\` or \`['comment']\`. */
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
const append = (renderer, parent, node) => (renderer ? renderer.insert(parent, node, null) : parent.append(node));

/** Whether a node is in the target: the way up from a container goes on at the node of its crossing. */
function attached(node) {
	for (;;) {
		const crossing = crossings.find((crossing) => crossing.container === node);
		const up = parentOf(node) ?? crossing?.node;
		if (!up) return node === target;
		node = up;
	}
}

/** Answers a call of \`embed\` or \`host\` with a connection or an exception. */
function connect(anchor, host, guest) {
	const { error, node, box, old, destroy } = answers[calls++] ?? { node: ['el', 'link'], box: ['fragment'], old: [], destroy: true };
	if (error) throw new Error(error);
	const crossing = { host, guest, anchor, node: node && create(host, node), container: create(guest, box) };
	for (const kind of old) append(guest, crossing.container, create(guest, kind));
	const n = crossings.push(crossing) - 1;
	log.push({ guest: idOf(guest), host: idOf(host), open: n });
	const connection = { node: crossing.node, container: crossing.container };
	if (destroy) {
		connection.destroy = () => {
			const { container } = crossing;
			log.push({ attached: attached(crossing.node), container: view(container), destroy: n, nodes: childrenOf(container).length });
		};
	}
	return connection;
}

/** A custom renderer whose nodes are objects that know the renderer. */
export function make(id, embed, host) {
	const node = (type, rest) => ({ id, type, parent: null, ...rest });
	/** The renderer gets its own nodes only. */
	const own = (node) => {
		if (node.id !== id) throw new Error('a node of another renderer');
		return node;
	};
	const remove = (node) => {
		if (!own(node).parent) return;
		node.parent.children.splice(node.parent.children.indexOf(node), 1);
		node.parent = null;
	};
	const renderer = {
		id,
		createFragment: () => node('fragment', { children: [] }),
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
			// find the marker that replaces the node of a connection: the node inserted before the anchor of the
			// crossing, which in the DOM is before the anchor when the container gets its first node
			for (const crossing of crossings) {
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
	if (embed) renderer.embed = ({ host, anchor }) => connect(anchor, host, renderer);
	if (host) renderer.host = ({ guest, anchor }) => connect(anchor, renderer, guest);
	return createRenderer(renderer);
}

let target;

/** The children of a node without markers: texts, elements with their renderer, and crossings with their number. */
function view(parent) {
	const out = [];
	for (const node of childrenOf(parent)) {
		const n = crossings.findIndex((crossing) => crossing.node === node);
		const [type, name] = kind(node);
		if (n !== -1) out.push({ cross: idOf(crossings[n].guest), n, node: kind(node), kids: view(crossings[n].container) });
		else if (type === 'el') out.push({ el: name, r: isDom(node) ? 'dom' : node.id, kids: view(node) });
		else if (type === 'text' && name !== '') {
			if (typeof out.at(-1) === 'string') out.push(out.pop() + name);
			else out.push(name);
		}
	}
	return out;
}

const only = (list, key) => list.filter((entry) => key in entry);
const byNumber = (list) => only(list, 'destroy').sort((x, y) => x.destroy - y.destroy);

/**
 * Mounts a component with \`renderer\` (null for the DOM) into a target that has the text \`old\`, and with \`anchor\`
 * the text \`after\`, which is the anchor. Then runs the steps, the last of which is the unmount, and compares each with
 * the results of the model.
 */
export async function run(assert, flushSync, Component, { renderer, anchor, answers: list, set }, steps) {
	answers = list;
	target = create(renderer, renderer ? ['fragment'] : ['el', 'main']);
	append(renderer, target, create(renderer, ['text', 'old']));
	const after = anchor && create(renderer, ['text', 'after']);
	if (after) append(renderer, target, after);
	let app;
	for (const [i, step] of steps.entries()) {
		const what = i === 0 ? 'mount' : step.set ? 'set ' + JSON.stringify(step.set) : 'unmount';
		let exception = null;
		try {
			if (i === 0) app = mount(Component, { target, ...(renderer && { renderer }), ...(after && { anchor: after }) });
			else if (step.set) set(step.set);
			else unmount(app);
			flushSync();
			if (step.settle) {
				await new Promise((fulfil) => setTimeout(fulfil));
				flushSync();
			}
		} catch (error) {
			exception = error;
		}
		assert.deepEqual(exception && exception.message, step.error, what + ': the exception');
		// whether an update creates or destroys first is not specified
		for (const key of ['open', 'onerror']) assert.deepEqual(only(log, key), only(step.log, key), what + ': the entries ' + key);
		assert.deepEqual(byNumber(log), byNumber(step.log), what + ': the calls of destroy');
		if (!step.unordered) assert.deepEqual(only(log, 'destroy'), only(step.log, 'destroy'), what + ': the order of the calls of destroy');
		assert.deepEqual(view(target), step.tree, what + ': the content of the target');
		log = [];
	}
}
`;

/* ------------------------------------------------------------------ programs */

const v = (x) => ['var', x];
const oops = (x) => ['oops', x];
/** Throws `x` when `x` is true and the exception that a `failed` snippet shows, in the scope as `error`, is not this one. */
const again = (x) => ['again', x];
const wait = (x) => ['await', x];
const el = (name, ...kids) => ['el', name, kids];
/** A component of the renderer `r` with the props `{ prop: name in the scope }`, and its template. */
const comp = (name, r, props, ...kids) => ['comp', name, r, Object.entries(props), kids];
/** In the template of a component: the content that the component element around it has, a snippet of the
 * component that contains it, whose renderer is `r`. */
const children = (r, ...kids) => ['children', r, kids];
const when = (x, kids, otherwise = []) => ['if', x, kids, otherwise];
const each = (x, item, ...kids) => ['each', x, item, kids];
/** @param {{ on?: boolean, failed?: any[], pending?: any[] }} h */
const boundary = ({ on = false, failed, pending }, ...kids) => ['bnd', on, failed ?? null, pending ?? null, kids];

/** The template as the model reads it. */
const plain = (t) => {
	if (typeof t === 'string') return t;
	const all = (kids) => kids && kids.map(plain);
	switch (t[0]) {
		case 'el':
			return ['el', t[1], all(t[2])];
		case 'comp':
			return ['comp', t[1], RENDERERS[t[2]], t[3], all(t[4])];
		case 'children':
			return ['children', RENDERERS[t[1]], all(t[2])];
		case 'if':
			return ['if', t[1], all(t[2]), all(t[3])];
		case 'each':
			return ['each', t[1], t[2], all(t[3])];
		case 'bnd':
			return ['bnd', t[1], all(t[2]), all(t[3]), all(t[4])];
	}
	return t;
};

/** The files of the components of a program. The names of the root component are fields of the state. */
function sources(root) {
	/** @type {Record<string, string>} */
	const files = {};
	const component = ([, name, r, props, body], top) => {
		const imports = new Set();
		let hasChildren = false;
		/** @type {(x: string, locals: string[]) => string} */
		const ref = (x, locals) => {
			if (x === 'error' && locals.includes('error')) return 'error.message';
			if (!top || locals.includes(x)) return x;
			imports.add("\timport { state } from './state.svelte.js';\n");
			return 'state.' + x;
		};
		const nodes = (kids, locals) => kids.map((t) => node(t, locals)).join('');
		const node = (t, locals) => {
			if (typeof t === 'string') return t;
			switch (t[0]) {
				case 'var':
					return `{${ref(t[1], locals)}}`;
				case 'oops':
					imports.add("\timport { oops } from './record.js';\n");
					return `{oops(${ref(t[1], locals)}, '${t[1]}')}`;
				case 'again':
					imports.add("\timport { oops } from './record.js';\n");
					return `{oops(${ref(t[1], locals)} && ${ref('error', locals)} !== '${t[1]}', '${t[1]}')}`;
				case 'await':
					return `{await ${ref(t[1], locals)}}`;
				case 'el':
					return `<${t[1]}>${nodes(t[2], locals)}</${t[1]}>`;
				case 'comp': {
					imports.add(`\timport ${t[1]} from './${t[1]}.svelte';\n`);
					component(t, false);
					const inner = find(t[4]);
					const ps = t[3].map(([p, x]) => ` ${p}={${ref(x, locals)}}`).join('');
					return inner ? `<${t[1]}${ps}>${nodes(inner[2], locals)}</${t[1]}>` : `<${t[1]}${ps} />`;
				}
				case 'children':
					hasChildren = true;
					return '{@render children()}';
				case 'if':
					return `{#if ${ref(t[1], locals)}}${nodes(t[2], locals)}${t[3].length ? `{:else}${nodes(t[3], locals)}` : ''}{/if}`;
				case 'each':
					return `{#each ${ref(t[1], locals)} as ${t[2]} (${t[2]})}${nodes(t[3], [...locals, t[2]])}{/each}`;
				case 'bnd': {
					if (t[1]) imports.add("\timport { caught } from './record.js';\n");
					const failed = t[2] ? `{#snippet failed(error)}${nodes(t[2], [...locals, 'error'])}{/snippet}` : '';
					const pending = t[3] ? `{#snippet pending()}${nodes(t[3], locals)}{/snippet}` : '';
					return `<svelte:boundary${t[1] ? ' onerror={caught}' : ''}>${nodes(t[4], locals)}${failed}${pending}</svelte:boundary>`;
				}
			}
			throw new Error(t[0]);
		};
		const template = nodes(body, []);
		const names = [...(top ? [] : props.map(([p]) => p)), ...(hasChildren ? ['children'] : [])];
		const script = [...imports].sort().join('') + (names.length ? `\tlet { ${names.join(', ')} } = $props();\n` : '');
		const options = r === 'dom' ? '' : `<svelte:options customRenderer="./${r}.js" />\n`;
		if (files[name + '.svelte']) throw new Error('two components ' + name);
		files[name + '.svelte'] = `${options}${script ? `<script>\n${script}</script>\n` : ''}${template}\n`;
	};
	component(root, true);
	return files;
}

/** The `children` in the template of a component, not in that of the components in it. */
function find(kids) {
	for (const t of kids ?? []) {
		if (typeof t === 'string') continue;
		if (t[0] === 'children') return t;
		const parts = { el: [t[2]], if: [t[2], t[3]], each: [t[3]], bnd: [t[4], t[2], t[3]] }[t[0]] ?? [];
		// the content of a component element in this template belongs to this component
		if (t[0] === 'comp') parts.push(find(t[4])?.[2]);
		for (const part of parts) {
			const inner = find(part);
			if (inner) return inner;
		}
	}
	return null;
}

const walk = (t, f) => {
	if (!Array.isArray(t)) return;
	if (typeof t[0] === 'string') f(t);
	for (const x of t) walk(x, f);
};

/** @typedef {{ name: string, spec: string[], description: string, mount: string, anchor?: boolean, root: any[], state?: Record<string, any>, steps?: Record<string, any>[], answers?: any[] }} Case */

/** @param {Case} c */
const input = (c) => {
	const scopes = [c.state ?? {}];
	for (const s of c.steps ?? []) scopes.push({ ...scopes.at(-1), ...s });
	const [, name, r, , body] = c.root;
	return {
		template: [plain(['comp', name, r, Object.keys(c.state ?? {}).map((x) => [x, x]), body])],
		mount: RENDERERS[c.mount],
		anchor: !!c.anchor,
		answers: c.answers ?? [],
		scopes
	};
};

const merge = (kids) => {
	const out = [];
	for (const k of kids) {
		if (typeof k === 'string' && typeof out.at(-1) === 'string') out.push(out.pop() + k);
		else out.push(typeof k === 'string' ? k : { ...k, kids: merge(k.kids) });
	}
	return out;
};

const js = (x) => JSON.stringify(x);

/** The files of a test. @param {Case} c @param {any[]} results */
function files(c, results) {
	/** @type {Record<string, string>} */
	const out = { 'record.js': RECORD, ...sources(c.root) };
	const waits = new Set();
	const used = new Set([c.mount]);
	walk(c.root, (t) => {
		if (t[0] === 'await') waits.add(t[1]);
		if (t[0] === 'comp') used.add(t[2]);
		if (t[0] === 'children') used.add(t[1]);
	});
	for (const r of used) if (r !== 'dom') out[r + '.js'] = `import { make } from './record.js';\nexport default make(${RENDERERS[r].join(', ')});\n`;
	const state = c.state ?? {};
	const names = Object.keys(state);
	if (names.length) {
		out['state.svelte.js'] =
			(waits.size
				? `/** The promises, by the names that the program awaits. */\nconst promises = {};\nconst promise = (x) => (promises[x] = Promise.withResolvers()).promise;\n`
				: '') +
			`export const state = $state({ ${names.map((x) => `${x}: ${waits.has(x) ? `promise('${x}')` : js(state[x])}`).join(', ')} });\n` +
			`/** Changes the state${waits.size ? ', and settles the promises' : ''}. */\nexport function set(values) {\n\tfor (const [x, value] of Object.entries(values)) {\n` +
			(waits.size ? "\t\tif (promises[x]) value.error ? promises[x].reject(new Error(value.error)) : promises[x].resolve(value);\n\t\telse state[x] = value;\n" : '\t\tstate[x] = value;\n') +
			'\t}\n}\n';
	}
	const root = c.root[1];
	out['main.svelte.js'] = [
		`import Root from './${root}.svelte';`,
		...(c.mount === 'dom' ? [] : [`import renderer from './${c.mount}.js';`]),
		...(names.length ? ["import { set } from './state.svelte.js';"] : []),
		"import { run } from './record.js';",
		'',
		`const options = { renderer: ${c.mount === 'dom' ? 'null' : 'renderer'}, anchor: ${!!c.anchor}, answers: ${js(c.answers ?? [])}${names.length ? ', set' : ''} };`,
		'export const test = (assert, flushSync, steps) => run(assert, flushSync, Root, options, steps);\n'
	].join('\n');
	const steps = results.map((s, i) => {
		const entries = s.log.map((e) => (e.container ? { ...e, container: merge(e.container) } : e));
		const step = {
			...(i && i <= (c.steps?.length ?? 0) ? { set: c.steps?.[i - 1] } : {}),
			...(waits.size ? { settle: true } : {}),
			error: s.error,
			...(s.log.some((e) => e.onerror) || c.unordered ? { unordered: true } : {}),
			log: entries,
			tree: merge(s.tree)
		};
		return `\t\t\t{\n${Object.entries(step).map(([k, x]) => `\t\t\t\t${k}: ${k === 'log' && x.length ? `[\n${x.map((e) => `\t\t\t\t\t${js(e)}`).join(',\n')}\n\t\t\t\t]` : js(x)}`).join(',\n')}\n\t\t\t}`;
	});
	out['test.js'] = `import { defineTest } from '#harness';

// Generated by tools/lean-packages/${KEY}.js
export default defineTest({
	spec: [${c.spec.map((s) => `'renderer.${s}'`).join(', ')}],
	description: ${js(c.description)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true${waits.size ? ', async: true' : ''} } },
	test({ module, flushSync, assert }) {
		return module.test(assert, flushSync, [
${steps.join(',\n')}
		]);
	}
});
`;
	return out;
}

/* ------------------------------------------------------------------ cases */

/** @type {Case[]} */
const cases = [];
const add = (name, spec, description, mount, root, rest = {}) => cases.push({ name, spec, description, mount, root, ...rest });
const link = (more = {}) => ({ node: ['el', 'link'], box: ['fragment'], old: [], destroy: true, ...more });

{
	const body = ['x', v('s'), when('b', [el('b', v('s'))]), each('l', 'i', el('i', v('i')))];
	const rest = { anchor: true, state: { s: '1', b: true, l: ['p', 'q'] }, steps: [{ s: '2', b: false, l: ['q', 'r', 'p'] }, { b: true, l: [] }] };
	add('anchor-in-place', ['mount.anchor'], 'content mounted with a custom renderer stays before the anchor through updates, and unmount leaves the target as it was', 'a', comp('Root', 'a', {}, ...body), rest);
	add('anchor-dom', ['mount.anchor'], 'a custom renderer component mounted in the DOM before an anchor', 'dom', comp('Root', 'a', {}, ...body), rest);
	add('anchor-dom-component', ['mount.anchor'], 'a DOM component mounted with a renderer before an anchor of this renderer', 'a', comp('Root', 'dom', {}, ...body), rest);
	add('no-anchor', ['mount.anchor'], 'without an anchor the content is at the end of the target', 'a', comp('Root', 'a', {}, ...body), { ...rest, anchor: false });
}

for (const [guest, host] of [['a', 'dom'], ['dom', 'a'], ['z', 'a']]) {
	add(
		`container-${guest}-in-${host}`,
		['cross.container', 'cross.teardown'],
		`the content of ${guest} in ${host} comes after the nodes that the container already has, which stay when the crossing is destroyed`,
		host,
		comp('Root', host, {}, when('b', [el('p', 'x', comp('Child', guest, { s: 's' }, 'y', v('s'), when('s', [])))])),
		{
			state: { b: true, s: '1' },
			steps: [{ s: '2' }, { b: false }, { b: true }],
			answers: [link({ box: ['el', 'box'], old: [['text', 'first'], ['el', 'second']] }), link({ node: null, old: [['text', 'third']] })]
		}
	);
}

for (const [guest, host] of [['a', 'dom'], ['dom', 'a'], ['z', 'a']]) {
	add(
		`keyed-${guest}-in-${host}`,
		['cross.node', 'cross.teardown', 'construct.keyed-each'],
		`the nodes of the crossings of ${guest} in ${host} move with the items of a keyed each block and are removed with them`,
		host,
		comp('Root', host, {}, 'x', each('l', 'i', v('i'), comp('Child', guest, { i: 'i', s: 's' }, el('c', v('i'), v('s')))), 'y'),
		{
			state: { l: ['p', 'q', 'r'], s: '1' },
			steps: [{ l: ['r', 'p', 'q'] }, { l: ['q', 't', 'r'], s: '2' }, { l: [] }, { l: ['q'] }],
			answers: [link(), link({ node: null }), link({ node: ['text', 'link'] })]
		}
	);
}
add(
	'keyed-nested',
	['cross.node', 'cross.reactivity', 'cross.teardown'],
	'crossings in elements, in a component and in the content of other crossings move with their items',
	'dom',
	comp('Root', 'dom', {}, each('l', 'i', comp('Wrap', 'dom', { i: 'i' }, el('p', comp('One', 'a', { i: 'i' }, v('i'), comp('Two', 'dom', { i: 'i' }, el('u', v('i')))))))),
	{ state: { l: ['p', 'q', 'r'] }, steps: [{ l: ['q', 'r', 'p'] }, { l: ['p', 'q'] }, { l: ['q', 's', 'p'] }] }
);

add(
	'teardown-nested',
	['cross.teardown', 'cross.node'],
	'destroy is called after the content and the node of a crossing are removed, first for the crossings in the content, and not for a connection without destroy',
	'dom',
	comp(
		'Root', 'dom', {},
		when('b', [
			comp('One', 'a', {}, 'one', comp('Two', 'dom', {}, el('p', comp('Three', 'z', {}, 'three'))), comp('Four', 'z', {}, 'four')),
			el('div', comp('Five', 'a', {}, el('five')))
		], ['else', comp('Six', 'a', {}, 'six')])
	),
	{ state: { b: true }, steps: [{ b: false }, { b: true }], answers: [link(), link({ node: null }), link({ destroy: false }), link({ node: null, box: ['el', 'box'] }), link()] }
);

for (const [host, guest] of [['dom', 'a'], ['a', 'dom'], ['a', 'z']]) {
	add(
		`props-${guest}-in-${host}`,
		['cross.reactivity'],
		`props and the state that a snippet uses stay reactive in content of ${guest} in ${host}, on both sides`,
		host,
		comp('Root', host, {}, v('s'), comp('Child', guest, { t: 's', b: 'b', l: 'l' }, v('t'), when('b', [el('b', v('t'))], ['no']), el('p', children(host, el('i', v('s')), each('l', 'j', v('j')))), each('l', 'k', el('k', v('k'))))),
		{ state: { s: '1', b: false, l: ['p'] }, steps: [{ s: '2' }, { b: true, l: ['q', 'p'] }, { s: '3', b: false, l: ['p', 'q', 'r'] }] }
	);
}

for (const [host, guest] of [['dom', 'a'], ['a', 'dom'], ['a', 'z']]) {
	const failed = ['failed ', v('error'), comp('Failed', guest, { s: 's' }, v('s'))];
	const content = (n) => ['x', comp('First' + n, guest, {}, 'first'), el('p', comp('Child' + n, guest, { a: 'a', b: 'b' }, 'child', comp('Inner' + n, host, { a: 'a' }, 'inner', oops('a')), when('b', ['b'])))];
	add(
		`error-update-${guest}-in-${host}`,
		['cross.boundary', 'construct.boundary'],
		`an exception of an update of content in ${guest} in ${host} goes to the boundary around the crossings, which are destroyed; the failed snippet stays reactive`,
		host,
		comp('Root', host, {}, 'before', boundary({ on: true, failed }, ...content('')), 'after', v('s')),
		{ state: { a: false, b: false, s: '1' }, steps: [{ b: true }, { a: true }, { s: '2' }] }
	);
	add(
		`error-mount-${guest}-in-${host}`,
		['cross.boundary', 'construct.boundary'],
		`an exception of the first render of content in ${guest} in ${host} goes to the nearest boundary that can handle it`,
		host,
		comp('Root', host, {}, boundary({ failed: ['outer'] }, 'x', boundary({ failed }, boundary({}, ...content('A')))), el('p', 'after')),
		{ state: { a: true, b: false, s: '1' }, steps: [{ s: '2' }], unordered: true }
	);
}
add(
	'error-inner-boundary',
	['cross.boundary'],
	'a boundary in the content of a crossing handles the exceptions of its own content, and the content around it stays; what it does not catch goes to the boundary of the host',
	'dom',
	comp(
		'Root', 'dom', {},
		boundary(
			{ failed: ['outer ', v('error')], on: true },
			'x',
			comp('Child', 'a', { a: 'a', b: 'b' }, 'child', boundary({ failed: ['inner ', el('b', v('error'))] }, comp('Inner', 'dom', { a: 'a' }, 'inner', oops('a'))), oops('b'))
		)
	),
	{ state: { a: false, b: false }, steps: [{ a: true }, { b: true }] }
);
add(
	'error-onerror-only',
	['cross.boundary', 'construct.boundary'],
	'a boundary without a failed snippet shows nothing after an exception of guest content, and the failed snippet of another is rendered through the renderer of its content',
	'a',
	comp(
		'Root', 'a', {},
		boundary({ on: true }, 'x', comp('One', 'dom', { a: 'a' }, oops('a'), 'one')),
		boundary({ on: true, failed: ['f', comp('Failed', 'dom', { b: 'b' }, 'failed', oops('b'))] }, comp('Two', 'dom', { a: 'a' }, oops('a'), 'two'))
	),
	{ state: { a: false, b: false }, steps: [{ a: true }] }
);
for (const [host, guest] of [['dom', 'a'], ['a', 'dom'], ['a', 'z']]) {
	add(
		`error-failed-again-${guest}-in-${host}`,
		['cross.boundary', 'construct.boundary'],
		`an exception of an update of a failed snippet, in content of ${guest} in ${host}, is handled by the same boundary again, and one of its rendering by the next one`,
		host,
		comp(
			'Root', host, {},
			boundary(
				{ on: true, failed: ['outer ', v('error')] },
				'x',
				boundary(
					{ on: true, failed: ['inner ', v('error'), comp('Failed', guest, { b: 'b', c: 'c', error: 'error' }, 'failed', again('b'), oops('c'))] },
					comp('One', guest, { a: 'a' }, oops('a'), 'one')
				)
			)
		),
		{ state: { a: false, b: false, c: false }, steps: [{ a: true }, { b: true }, { c: true }] }
	);
}
add(
	'error-connect',
	['cross.boundary', 'cross.connection-error'],
	'an exception of embed in an update destroys the crossings that the boundary has around the position',
	'dom',
	comp('Root', 'dom', {}, boundary({ failed: ['failed ', v('error')] }, comp('One', 'a', { b: 'b' }, 'one', comp('Two', 'dom', { b: 'b' }, when('b', [comp('Three', 'z', {}, 'three')]))))),
	{ state: { b: false }, steps: [{ b: true }], answers: [link(), link(), { error: 'no' }] }
);
add(
	'error-no-boundary',
	['cross.boundary'],
	'without a boundary that can handle it, an exception of guest content is thrown by the update, and the content stays',
	'dom',
	comp('Root', 'dom', {}, boundary({}, 'x', comp('One', 'a', { a: 'a' }, 'one', oops('a')))),
	{ state: { a: false }, steps: [{ a: true }] }
);

for (const [r, other] of [['a', 'dom'], ['dom', 'a'], ['a', 'z']]) {
	const content = () => ['c', wait('p'), el('p', v('s')), comp('Child', other, { s: 's' }, 'child', v('s'))];
	const h = { failed: ['failed ', v('error')], pending: ['pending', comp('Loading', other, { s: 's' }, el('l', v('s')))] };
	add(
		`pending-${other}-in-${r}`,
		['construct.boundary', 'cross.teardown'],
		`the pending snippet of a boundary in ${r}, with content of ${other}, is shown until the content has its value, and then the content replaces it`,
		r,
		comp('Root', r, {}, 'x', boundary(h, ...content()), 'y'),
		{ state: { p: null, s: '1' }, steps: [{ p: 'value' }, { s: '2' }] }
	);
	add(
		`pending-rejected-${other}-in-${r}`,
		['construct.boundary', 'cross.boundary', 'cross.teardown'],
		`when the promise is rejected, the pending snippet of ${r} and the content that waits, with their crossings of ${other}, are destroyed and the failed snippet is shown`,
		r,
		comp('Root', r, {}, 'x', boundary({ ...h, on: true }, ...content()), 'y'),
		{ state: { p: null, s: '1' }, steps: [{ p: { error: 'no' } }] }
	);
}
for (const [r, other] of [['a', 'dom'], ['dom', 'a'], ['a', 'z']]) {
	const inner = () =>
		boundary(
			{ on: true, failed: ['inner ', v('error')], pending: ['pending', comp('Loading', other, { a: 'a' }, 'loading', oops('a'))] },
			comp('Child', other, {}, 'child'),
			wait('p')
		);
	const root = () => comp('Root', r, {}, boundary({ on: true, failed: ['outer ', v('error')] }, 'x', inner()));
	add(
		`pending-throws-mount-${other}-in-${r}`,
		['cross.boundary', 'construct.boundary', 'cross.teardown'],
		`an exception of the first render of a pending snippet, in content of ${other} in ${r}, is handled by its boundary, and the crossings of the content that waits are destroyed`,
		r,
		root(),
		{ state: { p: null, a: true } }
	);
	add(
		`pending-throws-update-${other}-in-${r}`,
		['cross.boundary', 'construct.boundary', 'cross.teardown'],
		`an exception of an update of a pending snippet, in content of ${other} in ${r}, is handled by the boundary around that of the snippet`,
		r,
		root(),
		{ state: { p: null, a: false }, steps: [{ a: true }] }
	);
}
for (const [guest, host] of [['a', 'dom'], ['dom', 'a'], ['z', 'a']]) {
	add(
		`keyed-blocks-${guest}-in-${host}`,
		['cross.node', 'cross.reactivity', 'cross.teardown'],
		`the crossings of ${guest} in ${host} that are in blocks and boundaries of an item move with the item, and are not created again when nothing around them changes`,
		host,
		comp(
			'Root', host, {},
			each('l', 'i', when('b', [v('i'), comp('One', guest, { i: 'i', s: 's', b: 'b' }, 'one', v('i'), when('b', [comp('Two', host, { s: 's' }, el('two', v('s')))]))]), boundary({ failed: ['failed'] }, comp('Three', guest, { s: 's' }, v('s'))))
		),
		{ state: { l: ['p', 'q'], b: true, s: '1' }, steps: [{ l: ['q', 'p'] }, { s: '2' }, { l: ['r', 'p', 'q'], s: '3' }, { b: false }] }
	);
}
add(
	'pending-in-guest',
	['construct.boundary', 'cross.boundary'],
	'a promise in the content of a crossing makes the boundary of the host wait, and one in an inner boundary with a pending snippet does not',
	'dom',
	comp(
		'Root', 'dom', {},
		boundary(
			{ pending: ['pending'] },
			'x',
			comp('One', 'a', { p: 'p', q: 'q' }, 'one', el('p', wait('p')), boundary({ pending: [el('inner')] }, comp('Two', 'dom', { q: 'q' }, 'two', wait('q'))))
		)
	),
	{ state: { p: null, q: null }, steps: [{ p: 'P' }, { q: 'Q' }] }
);
add(
	'pending-unmount',
	['construct.boundary', 'cross.teardown'],
	'unmounting while a boundary shows its pending snippet destroys the crossings of the snippet and of the content that waits',
	'a',
	comp('Root', 'a', {}, boundary({ pending: ['pending', comp('Loading', 'dom', {}, 'loading')] }, 'x', wait('p'), comp('One', 'dom', {}, 'one'))),
	{ state: { p: null } }
);

/* ------------------------------------------------------------------ random programs */

/** @param {number} seed */
function random(seed) {
	let s = seed;
	const next = (n) => {
		s = (Math.imul(s, 1103515245) + 12345) >>> 0;
		return Math.floor((s / 2 ** 32) * n);
	};
	const pick = (xs) => xs[next(xs.length)];
	let count = 0;
	const names = { s: 'str', t: 'str', b: 'bool', c: 'bool', l: 'list', e: 'oops', f: 'oops' };
	const of = (type) => Object.keys(names).filter((x) => names[x] === type);
	const text = () => String.fromCharCode(97 + next(26)) + next(10);
	const nodes = (depth, r) => Array.from({ length: 1 + next(3) }, () => node(depth, r));
	const all = Object.keys(names).reduce((o, x) => ({ ...o, [x]: x }), {});
	const node = (depth, r) => {
		const k = depth <= 0 ? next(4) : next(18);
		if (k < 1) return text();
		if (k < 3) return v(pick(of('str')));
		if (k < 4) return next(3) ? v(pick(of('str'))) : oops(pick(of('oops')));
		if (k < 6) return el(pick(['section', 'div']), ...nodes(depth - 1, r));
		if (k < 11) {
			const g = pick(['dom', 'a', 'z']);
			const name = 'C' + count++;
			const body = nodes(depth - 1, g);
			if (next(3) === 0) body.splice(next(body.length + 1), 0, children(r, ...nodes(depth - 2, r)));
			return comp(name, g, all, ...body);
		}
		if (k < 13) return when(pick(of('bool')), nodes(depth - 1, r), next(2) ? nodes(depth - 1, r) : []);
		if (k < 15) return each('l', 'i', v('i'), ...nodes(depth - 1, r));
		return boundary({ on: next(2) === 0, ...(next(3) ? { failed: ['failed ', v('error'), ...nodes(depth - 2, r)] } : {}) }, ...nodes(depth - 1, r));
	};
	const list = () => {
		const xs = ['i1', 'i2', 'i3', 'i4', 'i5'].filter(() => next(2));
		for (let i = xs.length - 1; i > 0; i--) {
			const j = next(i + 1);
			[xs[i], xs[j]] = [xs[j], xs[i]];
		}
		return xs;
	};
	const value = (type, first) => (type === 'str' ? text() : type === 'bool' ? !!next(2) : type === 'list' ? list() : !first && next(5) === 0);
	const r = pick(['dom', 'a', 'z']);
	const root = comp('Root', r, {}, ...nodes(3, r));
	const state = Object.fromEntries(Object.entries(names).map(([x, type]) => [x, value(type, true)]));
	const steps = Array.from({ length: 3 }, () => Object.fromEntries(Object.entries(names).filter(() => next(2)).map(([x, type]) => [x, value(type, false)])));
	return { mount: pick(['dom', 'a', 'z']), anchor: !!next(2), root, state, steps, answers: Array.from({ length: 12 }, () => link({ node: pick([['el', 'link'], null]), old: next(3) ? [] : [['text', 'old']] })) };
}

/** Whether a random program can be compared: it has crossings and few nodes; an exception that no boundary handles
 * ends it; and at most one boundary handles one in a step, because the reference handles them later than the model
 * (an outer boundary can then remove an inner one before that, svelte-boundary.destroyed-before-handled). */
function comparable(c, results) {
	const size = js(c.root).length;
	const opened = results.flatMap((s) => s.log).filter((e) => 'open' in e).length;
	return size > 250 && size < 1500 && opened > 1 && opened < 25 && results.every((s) => !s.error);
}

const RANDOM_SPEC = ['mount.anchor', 'cross.container', 'cross.node', 'cross.teardown', 'cross.reactivity', 'cross.boundary', 'construct.boundary'];
{
	const wanted = Number(option('--runs', '12'));
	if (fuzz) cases.length = 0;
	const seed = Number(option('--seed', '22'));
	const tries = Array.from({ length: wanted * 12 }, (_, i) => random(seed * 100003 + i * 7919));
	const results = model(tries.map((c) => input(/** @type {any} */ (c))));
	let n = 0;
	for (const [i, c] of tries.entries()) {
		if (n === wanted) break;
		if (!comparable(c, results[i])) continue;
		add(`random-${String(++n).padStart(3, '0')}`, RANDOM_SPEC, `a random program of several renderers (${n})`, c.mount, c.root, { ...c, unordered: true });
	}
}

/* ------------------------------------------------------------------ output */

const results = model(cases.map(input));
/** @type {Map<string, string>} */
const wanted = new Map();
for (const [i, c] of cases.entries()) {
	for (const [file, text] of Object.entries(files(c, results[i]))) wanted.set(path.join(c.name, file), text);
}
const existing = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
const wrong = [...wanted].filter(([f, text]) => !existing.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== text).map(([f]) => f);
const extra = existing.filter((f) => !wanted.has(f));
if (check) {
	for (const f of wrong) console.error(`missing or different: ${f}`);
	for (const f of extra) console.error(`not generated: ${f}`);
	if (wrong.length || extra.length) process.exit(1);
	console.log(`${cases.length} tests are up to date`);
} else {
	for (const f of extra) fs.unlinkSync(path.join(OUT, f));
	for (const f of wrong) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), /** @type {string} */ (wanted.get(f)));
	}
	for (const e of fs.readdirSync(OUT, { withFileTypes: true })) {
		if (e.isDirectory() && fs.readdirSync(path.join(OUT, e.name)).length === 0) fs.rmdirSync(path.join(OUT, e.name));
	}
	console.log(`${cases.length} tests, ${wrong.length} files written, ${extra.length} removed`);
}
