#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-22-custom-renderers-06 from the Lean
 * model of formal/lean/SvelteElements/Pkg22CustomRenderers06*.lean (Annex D.12): components and snippets
 * that belong to several renderers, and the crossings between them.
 *
 *   node tools/lean-packages/22-custom-renderers-06.js [--check] [--model <svelte-model>]
 *
 * A test mounts a program and makes the conditions of its if blocks true, one after the other. After every
 * step it compares with the model:
 *
 * - the exception of `mount` or of the update; where no boundary can handle one, that `mount` itself throws it, and
 *   not a later flush;
 * - that all calls and starts of a mount come before `mount` returns, where no boundary can handle an exception;
 * - the calls of the `onerror` functions, with the name of the boundary and the exception;
 * - the calls of `embed` and `host`, in order with the starts of the components and snippets: the method, the
 *   this value, the properties of the argument, `parent` when the content is directly in an element, and that
 *   the anchor is a child of `parent` when the call is made;
 * - the tree of the target, with the renderer of every node: a crossing is the node of the connection or a
 *   marker (whose kind is compared) with the content of its container, which must be between two markers;
 * - that the DOM is the current renderer again.
 *
 * The model renders the `failed` snippet of a boundary at once; the reference renders it later in the same
 * flush, so where a boundary handles an exception the entries of the log are compared without their order.
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model. `--fuzz <directory> --runs <n>
 * --seed <s>` writes only random programs, with new seeds, to another directory.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '22-custom-renderers-06';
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

/* ------------------------------------------------------------------ renderers */

/** The renderers of the programs: `[id, embed, host]`. \`a\` and \`z\` are two renderers with the same methods. */
const RENDERERS = { dom: null, a: [0, true, true], e: [1, true, false], h: [2, false, true], n: [3, false, false], z: [4, true, true] };

const RECORD = `import { mount } from 'svelte';
import { createRenderer } from 'svelte/renderer';

/** The calls of \`embed\` and \`host\` and the starts of components and snippets, since the last check. */
let log = [];
/** The crossings that are not destroyed, and the answers to the next calls. */
const live = new Set();
let answers = [];
export const answer = (list) => (answers = [...list]);
export const enter = (what) => void log.push({ enter: what });
/** The \`onerror\` function of the boundary with this name. */
export const handled = (name) => (error) => void log.push({ handled: name, error: errorOf(error) });
const CODES = ['renderer_cannot_cross', 'snippet_renderer_mismatch', 'invalid_snippet_in_custom_renderer'];
/** An exception as the tests write it: its code, or its message (\`TypeError\` for every such exception). */
function errorOf(error) {
	const code = CODES.find((c) => error.message.includes(c));
	return code ? { code } : { message: error.name === 'TypeError' ? 'TypeError' : error.message };
}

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
	// the methods use \`this\`, which has to be the renderer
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
/** Mounts a component after a text, into content of \`renderer\` (null for the DOM). */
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
 * @param {any} expected \`error\`: the code or the message of the exception; \`log\`: the calls and starts, where
 *   \`parent\` is only given for content directly in an element; \`tree\`: the content of the target;
 *   \`unordered\`: the order of the log is not compared; \`sync\`: the calls, the starts and the exception come
 *   before \`mount\` returns; without \`log\` only the exception is compared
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
`;

/* ------------------------------------------------------------------ programs */

const el = (name, ...kids) => ['el', name, kids];
const comp = (name, props = {}, ...kids) => ['comp', name, Object.entries(props), kids];
const snippet = (name, ...kids) => ['snippet', name, kids];
const render = (e, opt = true) => ['render', e, opt];
const when = (id, ...kids) => ['if', id, false, kids];
const now = (...kids) => ['if', 'now', true, kids];
const each = (k, ...kids) => ['each', k, kids];
const key = (...kids) => ['key', kids];
const boundary = (failed, ...kids) => ['boundary', failed, null, kids];
/** A boundary with an onerror function, which has a name in the log. */
const catches = (name, failed, ...kids) => ['boundary', failed, name, kids];
const oops = (message) => ['oops', message];
const raw = (tag, text) => ['raw', tag, text];
const fn = ['fn'];
/** Values that are neither nullish nor functions. */
const truthy = ['other', true];
const falsy = ['other', false];
const or = (a, b) => ['or', a, b];
const link = { node: ['el', 'link'], box: ['fragment'] };
const bare = { node: null, box: ['fragment'] };

/** All nodes of a template. */
const walk = (kids, f) => {
	for (const t of kids) {
		if (typeof t === 'string') continue;
		f(t);
		if (Array.isArray(t.at(-1))) if (['el', 'comp', 'snippet', 'if', 'each', 'key', 'boundary'].includes(t[0])) walk(t.at(-1), f);
	}
};
const js = (v) => JSON.stringify(v);

/** The source of a component. */
function source(name, c, comps) {
	const imports = new Set();
	const names = new Set();
	const own = new Set();
	const raws = [];
	let plain = false;
	let handles = false;
	const ex = (e) => {
		if (e === null) return 'null';
		if (typeof e === 'string') {
			names.add(e);
			return e;
		}
		if (e[0] === 'raw') {
			raws.push(`\tconst raw${raws.length} = createRawSnippet(() => ({ render: () => '<${e[1]}>${e[2]}</${e[1]}>' }));\n`);
			return `raw${raws.length - 1}`;
		}
		if (e[0] === 'fn') {
			plain = true;
			return 'plain';
		}
		if (e[0] === 'other') return e[1] ? '1' : '0';
		return `(${ex(e[1])} ?? ${ex(e[2])})`;
	};
	const letter = c.r === 'dom' ? 'Dom' : c.r.toUpperCase();
	const start = (what) => {
		imports.add('Enter' + letter);
		return `<Enter${letter} what=${js(what)} />`;
	};
	const node = (t) => {
		if (typeof t === 'string') return t;
		const [type, a, b, k] = t;
		switch (type) {
			case 'el':
				return `<${a}>${nodes(b)}</${a}>`;
			case 'comp': {
				imports.add(a);
				const props = b.map(([n, e]) => ` ${n}={${ex(e)}}`).join('');
				const content = k.some((x) => x[0] !== 'snippet') ? start(`snippet children of ${name}`) + nodes(k) : nodes(k);
				return content ? `<${a}${props}>${content}</${a}>` : `<${a}${props} />`;
			}
			case 'snippet':
				own.add(a);
				return `{#snippet ${a}()}${start(`snippet ${a} of ${name}`)}${nodes(b)}{/snippet}`;
			case 'render':
				return `{@render ${ex(a)}${b ? '?.' : ''}()}`;
			case 'if':
				if (!b) imports.add('state');
				return `{#if ${b ? 'true' : `state.${a}`}}${nodes(k)}{/if}`;
			case 'each':
				return `{#each Array(${a})}${nodes(b)}{/each}`;
			case 'key':
				return `{#key 0}${nodes(a)}{/key}`;
			case 'boundary':
				if (b !== null) handles = true;
				return `<svelte:boundary${a === null ? '' : ` failed={${ex(a)}}`}${b === null ? '' : ` onerror={handled(${js(b)})}`}>${nodes(k)}</svelte:boundary>`;
			case 'oops':
				imports.add('Oops' + letter);
				return `<Oops${letter} message=${js(a)} />`;
		}
		throw new Error(type);
	};
	const nodes = (ts) => ts.map(node).join('');
	const template = nodes(c.body);
	const props = [...names].filter((x) => !own.has(x));
	const lines = [
		...(raws.length ? ["\timport { createRawSnippet } from 'svelte';\n"] : []),
		`\timport { enter${handles ? ', handled' : ''} } from './record.js';\n`,
		...[...imports].sort().map((i) => (i === 'state' ? "\timport { state } from './state.svelte.js';\n" : `\timport ${i} from './${i}.svelte';\n`)),
		...(props.length ? [`\tlet { ${props.join(', ')} } = $props();\n`] : []),
		...raws,
		...(plain ? ['\tfunction plain() {}\n'] : []),
		`\tenter(${js('component ' + name)});\n`
	];
	const options = c.r === 'dom' ? '' : `<svelte:options customRenderer="./${c.r}.js" />\n`;
	return `${options}<script>\n${lines.join('')}</script>\n${template}\n`;
}

/** @typedef {{ name: string, spec: string[], description: string, mount: string, comps: Record<string, { r: string, body: any[] }>, answers?: any[], show?: string[] }} Case */

/** @param {Case} c */
const input = (c) => ({
	comps: Object.entries(c.comps).map(([name, { r, body }]) => ({ name, renderer: RENDERERS[r], body })),
	answers: (c.answers ?? []).map((a) => (a.node === 'absent' ? { ...a, node: null } : a)),
	buf: true,
	mount: RENDERERS[c.mount],
	component: Object.keys(c.comps)[0],
	show: c.show ?? []
});

const merge = (kids) => {
	const out = [];
	for (const k of kids) {
		if (typeof k === 'string' && typeof out.at(-1) === 'string') out.push(out.pop() + k);
		else out.push(typeof k === 'string' ? k : { ...k, kids: merge(k.kids) });
	}
	return out;
};

/** How many exceptions the boundaries of a random program handled in a step: each that can has an onerror. */
const handlings = (s) => s.log.filter((e) => e.handled).length;
/** Whether a random program can be compared: not when a step ends in an exception after a boundary handled one,
 * because the content after that boundary is rendered before its failed snippet in the reference, not in the model. */
const comparable = (steps) => steps.every((s) => !(s.error && handlings(s)));

/** The files of a test. @param {Case} c @param {any[]} steps */
function files(c, steps) {
	let handles = false;
	for (const { body } of Object.values(c.comps)) walk(body, (t) => (handles ||= t[0] === 'boundary' && (t[1] !== null || t[2] !== null)));
	const unordered = c.unordered ?? handles;
	/** @type {Record<string, string>} */
	const out = {};
	const expected = [];
	for (const [i, s] of steps.entries()) {
		if (s.current !== 'dom') throw new Error('the current renderer');
		const log = s.log.map((e) => (e.enter ? { enter: e.enter } : e));
		const tree = merge(s.tree);
		// The reference handles an exception in a microtask, the model at once. When two boundaries handle one, the
		// outer can remove the inner before that (svelte-boundary.destroyed-before-handled), so that a random program,
		// where nobody looked at this, then compares only the exception and the tree.
		const quiet = c.random && handlings(s) > 1;
		expected.push({ error: s.error, ...(quiet ? {} : { log }), tree, ...(unordered && !quiet ? { unordered } : {}), ...(i || unordered ? {} : { sync: true }) });
		if (s.error) break;
	}
	const used = new Set([c.mount, ...Object.values(c.comps).map((x) => x.r)]);
	out['record.js'] = RECORD;
	out['Probe.svelte'] = 'probe\n';
	for (const [name, x] of Object.entries(c.comps)) out[name + '.svelte'] = source(name, x, c.comps);
	const all = Object.values(out).join('\n');
	for (const r of used) {
		const letter = r === 'dom' ? 'Dom' : r.toUpperCase();
		const options = r === 'dom' ? '' : `<svelte:options customRenderer="./${r}.js" />\n`;
		if (r !== 'dom') out[r + '.js'] = `import { make } from './record.js';\nexport default make(${RENDERERS[r].join(', ')});\n`;
		if (all.includes(`<Enter${letter} `)) out[`Enter${letter}.svelte`] = `${options}<script>\n\timport { enter } from './record.js';\n\tlet { what } = $props();\n\tenter(what);\n</script>\n`;
		if (all.includes(`<Oops${letter} `)) out[`Oops${letter}.svelte`] = `${options}<script>\n\tlet { message } = $props();\n\tthrow new Error(message);\n</script>\n`;
	}
	const ids = new Set();
	for (const { body } of Object.values(c.comps)) walk(body, (t) => t[0] === 'if' && !t[2] && ids.add(t[1]));
	if (ids.size) out['state.svelte.js'] = `export const state = $state({ ${[...ids].map((i) => `${i}: false`).join(', ')} });\n`;
	const root = Object.keys(c.comps)[0];
	out['main.svelte.js'] = [
		`import Root from './${root}.svelte';`,
		...(c.mount === 'dom' ? [] : [`import renderer from './${c.mount}.js';`]),
		...(ids.size ? ["import { state } from './state.svelte.js';"] : []),
		"import { answer, start, step, check } from './record.js';",
		'',
		`export const mount = (flushSync) => step(flushSync, () => start(Root, ${c.mount === 'dom' ? 'null' : 'renderer'}));`,
		...(ids.size ? ['export const show = (flushSync, id) => step(flushSync, () => (state[id] = true));'] : []),
		'export { answer, check };\n'
	].join('\n');
	const literal = (e) => `{\n\t\t\terror: ${js(e.error)}${e.log ? `,\n\t\t\tlog: [${e.log.map((x) => '\n\t\t\t\t' + js(x)).join(',')}${e.log.length ? '\n\t\t\t' : ''}]` : ''}${e.tree ? `,\n\t\t\ttree: ${js(e.tree)}` : ''}${e.unordered ? ',\n\t\t\tunordered: true' : ''}${e.sync ? ',\n\t\t\tsync: true' : ''}\n\t\t}`;
	const show = expected.length > 1;
	out['test.js'] = `import { defineTest } from '#harness';

// Generated by tools/lean-packages/${KEY}.js
export default defineTest({
	spec: [${c.spec.map((s) => `'renderer.${s}'`).join(', ')}],
	description: ${js(c.description)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	test({ module, flushSync, assert }) {
		const { ${[...(c.answers ? ['answer'] : []), 'check', 'mount', ...(show ? ['show'] : [])].join(', ')} } = module;
${c.answers ? `\t\tanswer(${js(c.answers)});\n` : ''}\t\tmount(flushSync);
${expected.map((e, i) => `${i ? `\t\tshow(flushSync, ${js(c.show[i - 1])});\n` : ''}\t\tcheck(assert, ${literal(e)});\n`).join('')}	}
});
`;
	return out;
}

/* ------------------------------------------------------------------ cases */

/** @type {Case[]} */
const cases = [];
const add = (name, spec, description, mount, comps, rest = {}) => cases.push({ name, spec, description, mount, comps, ...rest });

add('in-place-custom', ['construct.components', 'cross.when'], 'Components of the current renderer are rendered in place, in elements, blocks and updates, without a call of embed or host', 'a', {
	Root: { r: 'a', body: ['1', comp('Leaf'), el('box', comp('Mid'), '2'), each(2, comp('Leaf')), key(now(comp('Mid'))), when('later', el('row', comp('Mid')))] },
	Mid: { r: 'a', body: [comp('Leaf'), el('mid', comp('Leaf'))] },
	Leaf: { r: 'a', body: [el('leaf', 'x'), 'y'] }
}, { show: ['later'] });
add('in-place-without-methods', ['construct.components', 'cross.when'], 'A renderer without embed and host renders components and snippets of its own in place', 'n', {
	Root: { r: 'n', body: [comp('Mid', {}, 'c', comp('Leaf')), el('box', comp('Mid', { s: null }))] },
	Mid: { r: 'n', body: [el('mid', render('children')), render('s')] },
	Leaf: { r: 'n', body: ['leaf'] }
});
add('in-place-dom', ['construct.components', 'cross.when'], 'DOM components in DOM content are rendered in place when the feature is enabled', 'dom', {
	Root: { r: 'dom', body: [comp('Mid'), el('p', comp('Mid')), when('later', comp('Mid'))] },
	Mid: { r: 'dom', body: [el('b', 'x'), 'y'] }
}, { show: ['later'] });
add('same-methods-other-renderer', ['cross.when', 'cross.custom-in-custom'], 'Renderers are compared by identity: content of another renderer with the same methods crosses, and content of the first renderer inside it crosses back', 'a', {
	Root: { r: 'a', body: [comp('Other'), comp('Same')] },
	Other: { r: 'z', body: [el('other', comp('Same'), comp('Deep'))] },
	Same: { r: 'a', body: [el('same')] },
	Deep: { r: 'z', body: ['deep'] }
});

const GUESTS = Object.keys(RENDERERS);
for (const host of GUESTS) {
	const comps = { Root: { r: host, body: [] } };
	const methods = (r) => RENDERERS[r] ?? [null, false, false];
	const can = (g) => methods(g)[1] || methods(host)[2];
	const guests = GUESTS.filter((g) => g !== host);
	for (const g of guests) comps['G' + g] = { r: g, body: [el('g' + g, 'x')] };
	comps.Root.body = [
		...guests.filter(can).flatMap((g) => [el('box', comp('G' + g)), comp('G' + g)]),
		...guests.filter((g) => !can(g)).map((g) => catches('for ' + g, 'failed', 'content', comp('G' + g), 'more')),
		snippet('failed', el('failed'))
	];
	add('pairs-in-' + host, ['cross.when', 'cross.embed', 'cross.host', 'cross.error', 'cross.parent', ...(host === 'dom' ? [] : ['cross.custom-in-custom'])], `Content of every other renderer in content of ${host === 'dom' ? 'the DOM' : `a renderer ${['without embed and host', 'with host', 'with embed', 'with embed and host'][methods(host)[1] * 2 + methods(host)[2]]}`}: embed of the guest, otherwise host of the host, otherwise renderer_cannot_cross`, host, comps, guests.every(can) ? { unordered: false } : {});
}
const X = { r: 'e', body: [el('x', 'x')] };
add('cannot-cross-mount', ['cross.error'], 'renderer_cannot_cross is thrown by mount for a custom renderer component without embed in the DOM', 'dom', { Root: { r: 'h', body: ['x'] } });
add('cannot-cross-mount-dom-content', ['cross.error'], 'renderer_cannot_cross is thrown by mount for DOM content deep in content of a renderer without host', 'e', {
	Root: { r: 'e', body: [el('box', now(comp('Dom')))] },
	Dom: { r: 'dom', body: ['x'] }
});
add('cannot-cross-update', ['cross.error'], 'renderer_cannot_cross is thrown by the update that renders the content, and handled by a boundary around the block', 'dom', {
	Root: { r: 'dom', body: [boundary('failed', el('p', when('first', comp('Bad')))), when('second', comp('Bad')), snippet('failed', 'failed')] },
	Bad: { r: 'n', body: ['x'] }
}, { show: ['first', 'second'] });
add('cannot-cross-snippet', ['cross.error', 'snippet.cross'], 'renderer_cannot_cross for a snippet, inside the content of another renderer: the boundary there handles it', 'dom', {
	Root: { r: 'dom', body: [comp('E', { failed: 'fail' }, 'dom children'), snippet('fail', 'f')] },
	E: { r: 'e', body: [catches('of E', 'own', el('box', render('children'))), snippet('own', el('own'))] }
});
add('cannot-cross-onerror-only', ['cross.error', 'snippet.cross'], 'renderer_cannot_cross goes to the nearest boundary that can handle it: past one without onerror and failed and one whose failed is falsy, to one with only onerror, which shows nothing', 'dom', {
	Root: { r: 'dom', body: [catches('outer', 'failed', '1', catches('inner', null, 'x', el('p', boundary(null, boundary(falsy, 'y', comp('Bad'))), 'z')), '2'), snippet('failed', 'failed')] },
	Bad: { r: 'n', body: ['x'] }
});
add('cannot-cross-update-onerror', ['cross.error'], 'The same for updates: a boundary with only onerror handles the error of the first; the second leaves the update, and the content of the boundary that cannot handle it stays', 'dom', {
	Root: { r: 'dom', body: [catches('one', null, 'x', el('p', boundary(null, when('first', comp('Bad'))))), boundary(null, 'stays', el('q', when('second', '1', comp('Bad'))))] },
	Bad: { r: 'n', body: ['x'] }
}, { show: ['first', 'second'] });

add('embed-throws-mount', ['cross.connection-error'], 'An exception of embed is thrown by mount, and nothing is inserted', 'dom', { Root: { r: 'e', body: ['x'] } }, { answers: [{ error: 'no' }] });
add('host-throws-mount', ['cross.connection-error'], 'An exception of host is thrown by mount, and nothing is inserted', 'h', {
	Root: { r: 'h', body: ['1', comp('Dom'), '2'] },
	Dom: { r: 'dom', body: ['x'] }
}, { answers: [{ error: 'no' }] });
add('second-call-throws', ['cross.connection-error'], 'An exception of the second of three crossings: the third is not made', 'dom', {
	Root: { r: 'dom', body: [el('p', comp('X')), comp('X'), comp('X')] },
	X
}, { answers: [link, { error: 'second' }, link] });
add('embed-throws-boundary', ['cross.connection-error'], 'An exception of embed goes to the nearest boundary around the content, which shows its failed snippet and no node of the crossing', 'dom', {
	Root: { r: 'dom', body: [catches('outer', 'outer', el('p', catches('inner', 'inner', 'content', comp('X'), 'more'))), snippet('outer', 'outer'), snippet('inner', el('i', 'inner'))] },
	X
}, { answers: [{ error: 'no' }] });
add('host-throws-boundary-update', ['cross.connection-error'], 'An exception of host in an update goes to the nearest boundary, here one without a failed snippet, and on to the next', 'a', {
	Root: { r: 'a', body: ['1', catches('outer', 'outer', el('box', boundary(null, el('row', when('later', comp('Dom')))))), '2', snippet('outer', el('failed'))] },
	Dom: { r: 'dom', body: ['x'] }
}, { answers: [{ error: 'no' }], show: ['later'] });
add('embed-throws-update', ['cross.connection-error'], 'An exception of embed in an update that no boundary handles leaves the update', 'dom', {
	Root: { r: 'dom', body: [comp('X'), when('later', comp('X'))] },
	X
}, { answers: [link, { error: 'later' }], show: ['later'] });
add('error-in-failed-snippet', ['cross.error', 'cross.connection-error'], 'The failed snippet cannot cross: its error goes to the next boundary, which belongs to another renderer', 'dom', {
	Root: { r: 'dom', body: [catches('outer', 'outer', el('p', comp('E', {}, 'dom'))), snippet('outer', 'outer')] },
	E: { r: 'e', body: [catches('of E', 'children', oops('first'))] }
});
add('error-crosses-to-boundary', ['cross.connection-error', 'cross.error'], 'A connection that cannot be made two renderers away: the exception crosses to the boundary around it, and leaves mount without one', 'dom', {
	Root: { r: 'dom', body: [catches('outer', 'failed', comp('A')), snippet('failed', el('p', 'failed'))] },
	A: { r: 'a', body: [el('box', comp('N'))] },
	N: { r: 'e', body: [el('n', comp('Dom'))] },
	Dom: { r: 'dom', body: ['x'] }
});

add('no-node-in-dom', ['cross.no-node'], 'Connections without a node in the DOM: an empty text node, in elements, at the root and in blocks', 'dom', {
	Root: { r: 'dom', body: [el('p', '1', comp('X'), '2'), comp('X'), each(2, comp('X')), when('later', comp('X'))] },
	X
}, { answers: [bare, bare, bare, bare, bare, bare], show: ['later'] });
add('no-node-in-custom', ['cross.no-node'], 'Connections without a node in content of a custom renderer: a comment created with createComment', 'a', {
	Root: { r: 'a', body: [el('box', '1', comp('Dom'), '2'), comp('X'), render('nothing'), each(2, comp('Dom')), when('later', comp('Dom'))] },
	Dom: { r: 'dom', body: [el('p', 'x')] },
	X
}, { answers: [bare, bare, bare, bare, { node: 'absent', box: ['el', 'box'] }], show: ['later'] });
add('node-kinds', ['cross.no-node'], 'Connections with a node: the node is inserted, whatever its kind, and the containers are elements or fragments', 'dom', {
	Root: { r: 'dom', body: [el('p', comp('X')), comp('X'), comp('A')] },
	X,
	A: { r: 'a', body: [comp('Dom'), el('box', comp('X'))] },
	Dom: { r: 'dom', body: ['d'] }
}, { answers: [{ node: ['text', 'T'], box: ['el', 'one'] }, { node: ['el', 'canvas'], box: ['el', 'two'] }, bare, { node: ['text', 'U'], box: ['el', 'section'] }, link] });

add('each-instance', ['cross.per-instance', 'snippet.cross'], 'One call for each instance, in order, also for the instances inside each of them', 'dom', {
	Root: { r: 'dom', body: [each(3, el('li', comp('A'))), comp('A')] },
	A: { r: 'a', body: [comp('Dom'), each(2, el('row', comp('Dom')))] },
	Dom: { r: 'dom', body: ['d'] }
});
add('updates', ['cross.per-instance', 'cross.when'], 'Content that an update renders crosses then, from the renderer of its block, not from the one of the last render', 'dom', {
	Root: { r: 'dom', body: [when('one', comp('A'), comp('Dom')), comp('A')] },
	A: { r: 'a', body: [el('box', 'a'), comp('B')] },
	B: { r: 'h', body: [when('two', el('row', comp('Dom')), comp('B2'))] },
	B2: { r: 'h', body: ['b'] },
	Dom: { r: 'dom', body: ['d'] }
}, { show: ['two'] });
add('parents', ['cross.parent'], 'parent is the element when a component or a render tag is directly in it, and otherwise a node that contains the anchor', 'a', {
	Root: { r: 'a', body: [comp('Dom'), el('one', comp('Dom')), el('two', 'x', render('children', true), el('three', comp('Dom'), 'y')), el('four', key(comp('Dom'))), comp('Mid', {}, comp('Dom'))] },
	Mid: { r: 'a', body: [comp('Dom'), el('mid', render('children'), comp('Dom'))] },
	Dom: { r: 'dom', body: [el('p', comp('X')), comp('X')] },
	X
});
add('custom-in-custom', ['cross.custom-in-custom'], 'Three custom renderers inside each other, through embed with a host and host with a guest', 'dom', {
	Root: { r: 'dom', body: [comp('A')] },
	A: { r: 'a', body: [el('a', comp('H')), comp('E')] },
	H: { r: 'h', body: [el('h', comp('N'), comp('E'))] },
	N: { r: 'n', body: [el('n')] },
	E: { r: 'e', body: [el('e')] }
}, { answers: [link, { node: ['el', 'ah'], box: ['el', 'hbox'] }, bare, link, link] });

add('snippet-owner', ['snippet.owner', 'snippet.cross'], 'Snippets belong to the component that declares them, also when they are passed on and rendered in content of a third renderer', 'dom', {
	Root: { r: 'dom', body: [snippet('s', el('p', 'root'), comp('A')), comp('Pass', { s: 's' }), comp('Pass', { s: 's' }, el('b', 'children')), render('s')] },
	Pass: { r: 'a', body: [el('pass', render('s')), comp('End', { s: 's', c: 'children' }), snippet('unused', 'x')] },
	End: { r: 'z', body: [render('s'), el('end', render('c')), comp('Leaf', { s: 's', c: 'c' })] },
	Leaf: { r: 'dom', body: [render('s'), el('i', render('c'))] },
	A: { r: 'a', body: [el('a')] }
});
add('snippet-children', ['snippet.owner', 'snippet.cross'], 'Children and named snippets of a component element belong to the component that contains the element, and a snippet inside a snippet to the same component', 'a', {
	Root: { r: 'a', body: [comp('Dom', {}, snippet('named', el('named', comp('Leaf'))), el('row', 'x'), comp('Dom', {}, snippet('named', 'deep')))] },
	Dom: { r: 'dom', body: [el('p', render('children')), render('named'), when('later', el('q', render('children', true)))] },
	Leaf: { r: 'dom', body: ['leaf'] }
}, {});
add('snippet-each-render', ['snippet.cross', 'cross.per-instance'], 'Each render of a snippet has its own crossing, and a snippet of the current renderer has none', 'dom', {
	Root: { r: 'dom', body: [snippet('s', 'x'), snippet('own', 'y'), render('own'), comp('A', { s: 's' })] },
	A: { r: 'a', body: [snippet('own', el('own')), each(2, render('s'), render('own')), el('box', render('s')), when('later', render('s'))] }
}, { show: ['later'] });
add('snippet-failed', ['snippet.owner', 'snippet.cross'], 'The failed snippet of a boundary belongs to the component that declares it, in a mount and in an update', 'dom', {
	Root: { r: 'dom', body: [snippet('f', el('p', 'failed')), comp('A', { f: 'f' })] },
	A: { r: 'a', body: [el('box', boundary('f', 'content', oops('one'))), boundary('f', 'more', when('later', oops('two')))] }
}, { show: ['later'] });

const MISMATCH = ['snippet.mismatch'];
for (const [name, what, comps] of [
	['prop', 'a raw snippet from a prop', { Root: { r: 'dom', body: [comp('A', { s: raw('b', 'raw') })] }, A: { r: 'a', body: [el('box', render('s'))] } }],
	['local', 'a function of the component', { Root: { r: 'dom', body: [comp('A')] }, A: { r: 'a', body: [render(fn, false)] } }],
	['computed', 'a value computed at runtime', { Root: { r: 'dom', body: [comp('A', { t: fn })] }, A: { r: 'a', body: [el('box', render(or('s', 't')))] } }]
]) add('mismatch-' + name, MISMATCH, `A render tag in a custom renderer component throws snippet_renderer_mismatch for ${what}`, 'dom', comps);
add('mismatch-boundary', [...MISMATCH, 'snippet.raw'], 'snippet_renderer_mismatch is handled by the boundary around the render tag, whose DOM snippet can cross', 'dom', {
	Root: { r: 'dom', body: [snippet('f', 'failed'), comp('A', { f: 'f', s: raw('b', 'raw') })] },
	A: { r: 'a', body: [catches('one', 'f', el('box', render('s'))), catches('two', 'f', render(or(null, raw('b', 'own'))))] }
});
add('mismatch-other-values', MISMATCH, 'Values that are neither nullish nor functions, also a falsy one, are no snippets either: a render tag throws snippet_renderer_mismatch', 'dom', {
	Root: { r: 'dom', body: [comp('A', { s: truthy, t: falsy })] },
	A: { r: 'a', body: [catches('truthy', null, render('s')), catches('falsy', null, el('box', render('t'))), catches('computed', null, render(or('missing', 't'), false)), 'x'] }
});
add('mismatch-falsy-mount', MISMATCH, 'snippet_renderer_mismatch for a falsy value leaves mount', 'a', { Root: { r: 'a', body: ['x', render(or(null, falsy))] } });
add('mismatch-nullish', [...MISMATCH, 'snippet.cross'], 'Nullish values with optional chaining render nothing; a computed value that is a snippet renders it', 'dom', {
	Root: { r: 'dom', body: [snippet('t', 'x'), comp('A', { s: null, t: 't' })] },
	A: { r: 'a', body: [el('box', render('s')), render('missing'), render(or('s', 'missing')), render(or('s', 't'))] }
});
add('no-check-in-dom', [...MISMATCH, 'snippet.raw'], 'Render tags in DOM components do not check: raw snippets and functions, also from custom renderer components that pass them on', 'dom', {
	Root: { r: 'dom', body: [render(fn, false), render(raw('b', 'one')), comp('A', { s: raw('i', 'two'), f: fn })] },
	A: { r: 'a', body: [comp('Z', { s: 's', f: 'f' }), el('box', comp('Dom', { s: 's', f: 'f' }))] },
	Z: { r: 'z', body: [comp('Dom', { s: 's', f: 'f' }), comp('Dom', { s: raw('u', 'three'), f: null })] },
	Dom: { r: 'dom', body: [el('p', render('s')), render('f')] }
});
add('raw-failed-custom', ['snippet.raw'], 'A raw failed snippet of a boundary in a custom renderer component throws invalid_snippet_in_custom_renderer', 'a', {
	Root: { r: 'a', body: [catches('own', raw('b', 'raw'), el('box', oops('content')))] }
});
add('raw-failed-outer', ['snippet.raw'], 'invalid_snippet_in_custom_renderer goes to the next boundary, which shows a raw snippet in the DOM', 'dom', {
	Root: { r: 'dom', body: [catches('outer', raw('b', 'shown'), comp('A'))] },
	A: { r: 'a', body: [catches('inner', raw('i', 'invalid'), comp('Dom'))] },
	Dom: { r: 'dom', body: [oops('dom')] }
});
add('raw-failed-update', ['snippet.raw'], 'The same for an exception of an update', 'dom', {
	Root: { r: 'dom', body: ['1', catches('outer', raw('b', 'shown'), comp('A')), '2'] },
	A: { r: 'a', body: [boundary(raw('i', 'invalid'), el('box', when('later', oops('late'))))] }
}, { show: ['later'] });

/* ------------------------------------------------------------------ random programs */

/** mulberry32 */
function rngOf(s) {
	let a = s >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		chance: (p) => next() < p
	};
}

/** A random program: components C0 to C4, each uses only later ones. */
function random(seed) {
	const g = rngOf(seed);
	const boundaries = g.chance(0.4);
	const n = 5;
	const rs = Array.from({ length: n }, () => g.pick(['dom', 'dom', 'a', 'a', 'z', 'e', 'h', ...(boundaries ? ['n'] : [])]));
	const comps = {};
	let ids = 0;
	let snippets = 0;
	const show = [];
	for (let i = 0; i < n; i++) {
		const kids = (depth, scope, inEach) => {
			const own = [];
			const declared = [];
			if (depth > 0 && g.chance(0.3)) {
				const s = 's' + snippets++;
				declared.push(snippet(s, ...kids(depth - 1, scope, true)));
				own.push(s);
			}
			const names = [...scope, ...own];
			const ex = () => (g.chance(0.85) ? g.pick(names) : g.pick([null, or(g.pick(names), g.pick(names)), ...(boundaries || rs[i] === 'dom' ? [fn, raw('b', 'r'), falsy] : []), ...(boundaries ? [truthy] : [])]));
			const one = () => {
				const k = g.int(0, 11);
				const sub = (e = inEach) => (depth > 0 ? kids(depth - 1, names, e) : ['t']);
				if (k <= 2 && depth > 0) return el(g.pick(['box', 'row', 'cell']), ...sub());
				if (k <= 6 && i < n - 1) {
					const props = {};
					for (const p of ['p', 'q']) if (g.chance(0.4)) props[p] = ex() ?? 'p';
					const c = 'C' + g.int(i + 1, n - 1);
					return comp(c, props, ...(g.chance(0.5) ? sub(true) : []));
				}
				if (k <= 8) return render(ex() ?? 'p');
				if (k === 9 && depth > 0) {
					if (inEach || i > 0 || g.chance(0.3)) return now(...sub());
					const id = 'i' + ids++;
					show.push(id);
					return when(id, ...sub());
				}
				if (k === 10 && depth > 0) return g.chance(0.5) ? each(2, ...sub(true)) : key(...sub());
				if (k === 11 && boundaries && depth > 0) return (g.chance(0.85) ? catches('b' + ids++, g.chance(0.8) ? ex() : null, ...sub(), ...(g.chance(0.4) ? [oops('m' + g.int(0, 9))] : [])) : boundary(g.chance(0.5) ? null : falsy, ...sub()));
				return 'xyz'[g.int(0, 2)];
			};
			return [...declared, ...Array.from({ length: g.int(1, 3) }, one)];
		};
		comps['C' + i] = { r: rs[i], body: kids(3, ['p', 'q', 'children'], false) };
	}
	const mount = g.chance(0.5) ? rs[0] : g.pick(['dom', 'a', 'h']);
	const kind = () => g.pick([link, bare, { node: ['text', 'T'], box: ['el', 'one'] }, { node: ['el', 'canvas'], box: ['el', 'two'] }]);
	const answers = boundaries ? undefined : Array.from({ length: 12 }, () => (g.chance(0.02) ? { error: 'no' } : kind()));
	return { mount, comps, show, ...(answers ? { answers } : {}) };
}

/** Unique names of components, and no unused ones. */
function prune(c) {
	const used = new Set(['C0']);
	for (const name of Object.keys(c.comps)) if (used.has(name)) walk(c.comps[name].body, (t) => t[0] === 'comp' && used.add(t[1]));
	return { ...c, random: true, comps: Object.fromEntries(Object.entries(c.comps).filter(([n]) => used.has(n))) };
}

/** Whether a program renders at most `max` nodes, as if nothing threw. */
function small(c, max) {
	let n = 0;
	const value = (env, e) => (typeof e === 'string' ? env.get(e) : e?.[0] === 'or' ? (value(env, e[1]) ?? value(env, e[2])) : null);
	const nodes = (ts, env) => {
		const inner = new Map(env);
		for (const t of ts) if (t[0] === 'snippet') inner.set(t[1], [t[2], env]);
		for (const t of ts) {
			if (++n > max) return;
			const [type, a, b, k] = t;
			if (typeof t === 'string' || type === 'snippet' || type === 'oops') continue;
			if (type === 'comp') {
				const props = new Map(b.map(([x, e]) => [x, value(inner, e)]));
				for (const x of k) if (x[0] === 'snippet') props.set(x[1], [x[2], inner]);
				if (!props.has('children') && k.length) props.set('children', [k, inner]);
				nodes(c.comps[a].body, props);
			} else if (type === 'render') {
				const v = value(inner, a);
				if (v) nodes(...v);
			} else if (type === 'each') for (let i = 0; i < a; i++) nodes(b, inner);
			else nodes(t.at(-1), inner);
			if (type === 'boundary') {
				const v = value(inner, a);
				if (v) nodes(...v);
			}
		}
	};
	nodes(c.comps.C0.body, new Map());
	return n <= max;
}

const SPEC = ['construct.components', 'cross.when', 'cross.embed', 'cross.host', 'cross.error', 'cross.parent', 'cross.per-instance', 'cross.no-node', 'snippet.owner', 'snippet.cross'];
if (fuzz) {
	cases.length = 0;
	const seed = Number(option('--seed', 1));
	for (let i = 0; i < Number(option('--runs', 100)); i++) {
		const c = prune(random(seed * 100003 + i));
		if (small(c, 150) && comparable(model([input(c)])[0])) add(`random-${seed + i}`, SPEC, 'A random program', '', {}, c);
	}
} else {
	// random programs with enough crossings and different exceptions
	const wanted = 10;
	const found = [];
	const kinds = new Set();
	const seeds = Array.from({ length: 200 }, (_, i) => i + 1).filter((s) => small(prune(random(s)), 80));
	const candidates = seeds.map((s) => prune(random(s)));
	const outputs = model(candidates.map(input));
	for (const [i, c] of candidates.entries()) {
		if (found.length === wanted) break;
		const s = seeds[i];
		const [first, ...rest] = outputs[i];
		const calls = [first, ...rest].flatMap((x) => x.log).filter((x) => x.call);
		const error = JSON.stringify(first.error);
		if (calls.length < 4 || calls.length > 14 || !comparable(outputs[i])) continue;
		if (first.error && kinds.has(error)) continue;
		kinds.add(error);
		found.push({ ...c, seed: s });
	}
	for (const [i, { seed, ...c }] of found.entries()) add(`random-${i + 1}`, SPEC, `A random program with several renderers (seed ${seed})`, '', {}, c);
}

/* ------------------------------------------------------------------ output */

const results = model(cases.map(input));
/** @type {Map<string, string>} */
const wanted = new Map();
cases.forEach((c, i) => {
	for (const [file, text] of Object.entries(files(c, results[i]))) wanted.set(path.join(c.name, file), text);
});

const existing = [];
(function list(dir) {
	if (!fs.existsSync(dir)) return;
	for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
		if (e.isDirectory()) list(path.join(dir, e.name));
		else existing.push(path.relative(OUT, path.join(dir, e.name)));
	}
})(OUT);
if (check) {
	const bad = [];
	for (const [f, text] of wanted) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) bad.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) bad.push(`different: ${f}`);
	}
	for (const f of existing) if (!wanted.has(f)) bad.push(`extra: ${f}`);
	if (bad.length) {
		console.error(bad.slice(0, 20).join('\n'));
		console.error(`${bad.length} file(s) of ${path.relative(ROOT, OUT)} are not up to date: run node tools/lean-packages/${KEY}.js`);
		process.exit(1);
	}
	console.log(`${cases.length} tests up to date`);
} else {
	for (const f of existing) if (!wanted.has(f)) fs.rmSync(path.join(OUT, f));
	for (const [f, text] of wanted) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	for (const e of fs.existsSync(OUT) ? fs.readdirSync(OUT, { withFileTypes: true }) : []) {
		if (e.isDirectory() && fs.readdirSync(path.join(OUT, e.name)).length === 0) fs.rmdirSync(path.join(OUT, e.name));
	}
	console.log(`wrote ${cases.length} tests to ${path.relative(ROOT, OUT)}`);
}
