#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-22-custom-renderers-05 from the Lean
 * model of formal/lean/SvelteElements/Pkg22CustomRenderers05*.lean (Annex D.12): the event listeners of
 * custom renderer content.
 *
 *   node tools/lean-packages/22-custom-renderers-05.js [--check] [--model <svelte-model>]
 *
 * A test mounts a component of a custom renderer, changes its state and unmounts it. After every step it
 * compares with the model:
 *
 * - the elements, their renderers, and which of them are the same nodes as before;
 * - the calls of `addEventListener` and `removeEventListener` of all renderers, for each element: the
 *   renderer, the type, the options, and which listener function; no other call is made;
 * - what each attached listener calls when the test calls it as a renderer could, with a this value and
 *   arguments: the handler, the this value and the arguments, or the exception.
 *
 * The `context-*` tests make the renderer call a listener synchronously from an effect, from a derived and
 * from outside, and compare the values of the signals, the exception and the dependencies of the caller.
 *
 * The `on-current*` tests call `on` in the scripts of components, in effects, and in both in content of other
 * renderers inside, and compare the calls of all renderers. They call a function that `on` returned only while the
 * renderer of this `on` is current: otherwise the reference uses the current renderer or the DOM (a defect).
 *
 * What the specification leaves open is not tested: the order of the event attributes of one element, and
 * whether the options have a `passive` property. In merged objects no handler is falsy without being
 * nullish: the reference defect of sec-event-spread (`03-event-spread.md`, second note).
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model. `--fuzz <directory> --runs <n>
 * --seed <s>` writes only random templates, with new seeds, to another directory.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '22-custom-renderers-05';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const args = process.argv.slice(2);
const fuzz = args.includes('--fuzz') ? path.resolve(args[args.indexOf('--fuzz') + 1]) : null;
const option = (name, value) => (args.includes(name) ? Number(args[args.indexOf(name) + 1]) : value);
const OUT = fuzz ?? path.join(ROOT, 'tests/suite/90-formal-pkg-' + KEY);
const check = args.includes('--check');
if (args.includes('--model')) process.env.SVELTE_MODEL_BIN = args[args.indexOf('--model') + 1];

// after SVELTE_MODEL_BIN is set: front.js reads it when it is loaded
const { convert } = await import('../lean-check/convert.js');
const { astItem, runAst, BIN } = await import('../lean-syntax/front.js');
const { declarations } = await import('../lean-check/unified.js');

/** @param {any[]} inputs */
function model(inputs) {
	const res = spawnSync(BIN, ['elements-pkg-' + KEY], { cwd: ROOT, input: JSON.stringify(inputs), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	const out = JSON.parse(res.stdout);
	inputs.forEach((x, i) => {
		if (out[i]?.error !== undefined && out[i].vals === undefined) throw new Error(`model: ${JSON.stringify(out[i].error)} for ${JSON.stringify(x).slice(0, 300)}`);
	});
	return out;
}

/** The abstract syntax of the sources, by the Lean front end. */
async function parse(sources) {
	const items = sources.map((source) => {
		const it = astItem(source, { fragments: convert(source, {}).syntax.fragments });
		return { ...it, declarations: declarations(source, it) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	return asts.map((o, i) => {
		if (!o.ok) throw new Error(`the model rejects: ${sources[i]}`);
		return o.component;
	});
}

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

/* ------------------------------------------------------------------ values */

const js = (v) => JSON.stringify(v);

/** A function of the program: a handler (0 to 9), or an action or attachment (from 10 on). */
class Fn {
	/** @param {number} n */
	constructor(n) {
		this.n = n;
	}
}
const [H0, H1, H2, H3] = [0, 1, 2, 3].map((n) => new Fn(n));
const user = (n) => new Fn(10 + n);

/** A value as the input of the model (`jsonVal` of package 03). */
function toModel(v) {
	if (v === undefined) return { $: 'undefined' };
	if (v instanceof Fn) return { $: 'function', n: v.n };
	if (Array.isArray(v)) return v.map(toModel);
	if (v && typeof v === 'object') return { o: Object.entries(v).map(([k, x]) => [k, toModel(x)]) };
	return v;
}
const key = (k) => (/^[A-Za-z_$][\w$]*$/.test(k) ? k : js(k));
/** A value as source text. */
function code(v) {
	if (v === undefined) return 'undefined';
	if (v instanceof Fn) return `F[${v.n}]`;
	if (Array.isArray(v)) return `[${v.map(code).join(', ')}]`;
	if (v && typeof v === 'object') return Object.keys(v).length ? `{ ${Object.entries(v).map(([k, x]) => `${key(k)}: ${code(x)}`).join(', ')} }` : '{}';
	return js(v);
}
/** A value of the model as source text. */
function modelCode(v) {
	if (Array.isArray(v)) return `[${v.map(modelCode).join(', ')}]`;
	if (v && typeof v === 'object') {
		if (v.o) return v.o.length ? `{ ${v.o.map(([k, x]) => `${key(k)}: ${modelCode(x)}`).join(', ')} }` : '{}';
		if (v.$ === 'undefined') return 'undefined';
		throw new Error(`unexpected value ${js(v)}`);
	}
	return js(v);
}

/* ------------------------------------------------------------------ actions and attachments */

const on = (type, h, opts) => ['on', type, h, opts];
const off = (i) => ['off', i];
/** What the function \`user(n)\` does with the element, and which functions of \`on\` its teardown calls. */
const USERS = [
	{ run: [on('ping', H0, { capture: true })], tear: [0] },
	{ run: [on('ping', H1, { once: 1 }), on('Pong', H2, { capture: false, passive: true })], tear: [1, 0] },
	{ run: [on('a', H0), off(0), on('a', H3, {}), on('b', H1, { capture: true })], tear: [2] },
	{ run: [on('ping', H2, {})], tear: [] }
];

const FUNCTIONS = `import { on } from 'svelte/events';

/** The calls of handlers. */
export const log = [];
export const THIS = { name: 'this' };
export const ARGS = [{ type: 'any' }, 2, 'three', null, undefined, [6]];

const user = (run, tear) => (element) => {
	const offs = run(element);
	const teardown = () => tear.forEach((i) => offs[i]());
	// a function for an attachment, an object with \`destroy\` for an action
	return Object.assign(teardown, { destroy: teardown });
};
const handler = (n) =>
	function (...args) {
		log.push([n, this, args]);
	};

/** The functions of the program by their number: handlers, and from 10 on actions and attachments. */
export const F = [];
for (let n = 0; n < 10; n++) F.push(handler(n));
${USERS.map(({ run, tear }) => {
	let n = 0;
	const lines = run.map((o) => (o[0] === 'off' ? `\t\toff${o[1]}();\n` : `\t\tconst off${n++} = on(element, ${js(o[1])}, ${code(o[2])}${o[3] ? `, ${code(o[3])}` : ''});\n`));
	return `F.push(\n\tuser((element) => {\n${lines.join('')}\t\treturn [${Array.from({ length: n }, (_, i) => 'off' + i).join(', ')}];\n\t}, ${js(tear)})\n);\n`;
}).join('')}`;

const HARNESS = `import { mount } from 'svelte';
import { createRenderer } from 'svelte/renderer';
import { log, THIS, ARGS } from './functions.js';

/** The calls of addEventListener and removeEventListener since the last check, and the mounted content. */
let calls = [];
let root;

/** A custom renderer. Its crossings are elements named "crossing", with their \`container\`. */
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

/** Mounts a component into content of \`renderer\` (null for the DOM). */
export function start(Component, renderer) {
	root = renderer ? renderer.createFragment() : document.createElement('div');
	return mount(Component, renderer ? { target: root, renderer } : { target: root });
}

/** The elements so far by their number in the expected results, and their listeners by the name of the listener. */
const known = new Map();
const listeners = new Map();

/** Whether the options are the expected ones: \`{ capture }\` for an event attribute, or what \`on\` was called with. */
function options(assert, actual, wanted, where) {
	if (wanted === undefined || 'attribute' in wanted) assert.equal(!!actual?.capture, wanted?.attribute ?? false, 'the capture option of ' + where);
	else assert.deepEqual(actual, wanted, 'the options of ' + where);
	if (wanted?.attribute) assert.equal(actual.capture, true, 'capture is true: ' + where);
}

/**
 * Compares the elements and the listener calls since the last check with the expected ones.
 * @param {any} assert
 * @param {any[]} tree an element is \`[number, renderer, name, ...children]\`, a crossing \`{ to, number, children }\`
 * @param {any[]} expected for each element with listeners \`{ element, renderer, calls, attached }\`: the calls
 *   \`[op, type, options, listener]\`, and the attached listeners \`[listener, handler, error]\`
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
`;

const VARS = ['h', 'k', 'v', 'o', 'w', 'f', 'g', 't', 'xs'];
const STATE = `class State {\n${VARS.map((v) => `\t${v} = $state.raw();\n`).join('')}}\nexport const state = new State();\n`;
/** The renderers: two custom renderers, which can cross into each other and into the DOM, and the DOM. */
const RENDERERS = { a: [0, [true, true]], b: [1, [true, true]], dom: null };

const optionsOf = ({ r = 'a' }) => (r === 'dom' ? '' : `<svelte:options customRenderer="./${r}.js" />\n`);
const importsOf = (c) =>
	Object.keys(c.comps ?? {})
		.filter((n) => c.template.includes('<' + n))
		.map((n) => `\timport ${n} from './${n}.svelte';\n`)
		.join('');
const scene = (c) => {
	const vars = VARS.filter((v) => v in c.steps[0]);
	return `${optionsOf(c)}<script>\n${importsOf(c)}\timport { state } from './state.svelte.js';\n${vars.map((v) => `\tlet ${v} = $derived(state.${v});\n`).join('')}</script>\n${c.template}\n`;
};
const child = (x) => {
	const names = Object.entries(x.props ?? {}).map(([n, d]) => (d === null ? n : `${n} = ${d}`));
	const lines = importsOf(x) + (names.length ? `\tlet { ${names.join(', ')} } = $props();\n` : '');
	return `${optionsOf(x)}${lines ? `<script>\n${lines}</script>\n` : ''}${x.template}\n`;
};
// a component of `comps` can use the others
const childrenOf = (c) => Object.entries(c.comps ?? {}).map(([name, x]) => [name, { ...x, comps: c.comps }]);

/** The expected results of a step as arguments of `check`. */
function expectation(step) {
	const node = (n) =>
		typeof n === 'string' || n.c !== undefined
			? []
			: n.el
				? [`[${[n.x, js(n.r), js(n.r === 'dom' ? n.el.toLowerCase() : n.el), ...n.kids.flatMap(node)].join(', ')}]`]
				: [`{ to: ${js(n.cross)}, number: ${n.x}, children: [${n.kids.flatMap(node).join(', ')}] }`];
	const id = ([kind, a, b]) => js(kind === 'attr' ? `attribute ${a}` : `on ${a}.${b}`);
	const opts = (o) => ('given' in o ? modelCode(o.given) : `{ attribute: ${o.capture} }`);
	const elements = step.elements
		.filter((e) => e.calls.length || e.attached.length)
		.map((e) => {
			if (e.on.some((r) => r !== e.r)) throw new Error('a call on another renderer');
			const calls = e.calls.map(([op, type, o, l]) => `[${js(op)}, ${js(type)}, ${opts(o)}, ${id(l)}]`);
			const attached = e.attached.map(([l, { log, error }]) => {
				if (log.length > 1) throw new Error('one handler');
				return `[${id(l[3])}, ${log[0]?.[0]?.n ?? null}, ${error === null ? null : js(error)}]`;
			});
			return `\n\t\t\t{ element: ${e.x}, renderer: ${js(e.r)}, calls: [${calls.join(', ')}], attached: [${attached.join(', ')}] }`;
		});
	return `[${step.tree.flatMap(node).join(', ')}], [${elements.join(',')}${elements.length ? '\n\t\t' : ''}]`;
}

function files(c, steps) {
	const mounted = c.mount ?? c.r ?? 'a';
	const checks = steps
		.map((r, i) => {
			const change = c.steps[i] === null ? '\t\tunmount();\n\t\tflushSync();\n' : i ? `\t\tset(${code(c.steps[i])});\n${c.flush === false ? '' : '\t\tflushSync();\n'}` : '';
			return `${change}\t\tcheck(assert, ${expectation(r)});\n`;
		})
		.join('');
	const used = Object.keys(RENDERERS).filter((r) => r !== 'dom' && [c, ...Object.values(c.comps ?? {}), { r: mounted }].some((x) => (x.r ?? 'a') === r));
	const out = {
		'renderer.js': HARNESS,
		'functions.js': FUNCTIONS,
		'state.svelte.js': STATE,
		'Scene.svelte': scene(c),
		'main.svelte.js': `import * as svelte from 'svelte';\nimport Scene from './Scene.svelte';\nimport { state } from './state.svelte.js';\nimport { start } from './renderer.js';\nimport { F } from './functions.js';\n${mounted === 'dom' ? '' : `import renderer from './${mounted}.js';\n`}\nlet instance;\nexport const set = (values) => Object.assign(state, values);\nexport function run() {\n\tset(${code(c.steps[0])});\n\tinstance = start(Scene, ${mounted === 'dom' ? 'null' : 'renderer'});\n}\nexport const unmount = () => svelte.unmount(instance);\nexport { check } from './renderer.js';\nexport { F };\n`,
		'test.js': testFile(c, `		const { run, set, unmount, check, F } = module;
		run();
		flushSync();
${checks}`)
	};
	for (const r of used) out[r + '.js'] = `import { make } from './renderer.js';\nexport default make(${RENDERERS[r][0]});\n`;
	for (const [n, x] of childrenOf(c)) out[n + '.svelte'] = child(x);
	return out;
}

const testFile = (c, body) => `import { defineTest } from '#harness';

// Generated by tools/lean-packages/${KEY}.js
export default defineTest({
	spec: [${c.spec.map((s) => `'renderer.event.${s}'`).join(', ')}],
	description: ${js(c.description)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	test({ module, flushSync, assert }) {
${body}	}
});
`;

/* ------------------------------------------------------------------ cases */

const [LISTENER, CAPTURE, ARGUMENTS, UPDATE, SPREAD, DESTROY, ON] = ['listener', 'capture', 'arguments', 'handler-update', 'spread', 'no-remove-on-destroy', 'on'];

const SLOT = { props: { p: null, q: null, children: null }, template: '<in-A onclick={p} {...q}></in-A>{@render children?.()}' };
const NAMES = ['onclick', 'onclickcapture', 'onClick', 'onFooCapture', 'onfoocapture', 'ongotpointercapture', 'ongotpointercapturecapture', 'onlostpointercapture', 'onlostpointercapturecapture', 'onGotpointercapture', 'on', 'oncapture', 'oncapturecapture', 'onmy-event', 'ontouchstart', 'ontouchmovecapture', 'onpointerdown', 'onload'];

/** @type {any[]} */
const cases = [
	{
		name: 'names',
		spec: [LISTENER, CAPTURE],
		description: 'Each event attribute adds one listener whose type is the name without on, with its case, and without the suffix capture, which sets the capture option, except for ongotpointercapture and onlostpointercapture',
		template: `<box ${NAMES.map((n, i) => `${n}={${i % 2 ? 'h' : 'k'}}`).join(' ')}></box><video onclick="{h}" onplay={k} Onx={v} on1="{v ? h : k}"></video><textarea oninput={h}></textarea>`,
		steps: [{ h: H0, k: H1, v: 1 }, { h: H2, k: H1, v: 0 }, null]
	},
	{
		name: 'names-spread',
		spec: [SPREAD, CAPTURE],
		description: 'A property of a spread, and an event attribute next to one, have the type and the capture option of an event attribute with this name; keys with another case of on add no listener',
		template: '<box {...o}></box><box onclick={h} onfoocapture={k} {...w}></box><svelte:element this={"dyn"} {...w} onkeydowncapture={h}></svelte:element>',
		steps: [
			{ h: H0, k: H1, o: { ...Object.fromEntries(NAMES.map((n, i) => [n, [H0, H1, H2][i % 3]])), Onfoo: H3, ONfoo: H3, oN1: H3, $$onx: H3 }, w: { onclick: H2, On: 1 } },
			{ h: H1, k: H1, o: { onclick: H0, onclickcapture: null, ongotpointercapture: H2, ongotpointercapturecapture: undefined, on: H3 }, w: { on: H0 } },
			null
		]
	},
	{
		name: 'handler-update',
		spec: [LISTENER, UPDATE, ARGUMENTS],
		description: 'Without a spread attribute, the listener is added when the element is created, also when the handler is null or undefined, and stays when the handler changes; it calls the current handler, does nothing when it is nullish, and throws a TypeError when it is not callable',
		template: '<box onping={h} onpingcapture={k} a={v}></box><box onping={v ? h : null} onpong={v && k}></box><box onping={o.x}></box>',
		steps: [
			{ h: undefined, k: null, v: 1, o: { x: H0 } },
			{ h: H0, k: H1, v: 1, o: { x: undefined } },
			{ h: H1, k: H1, v: 0, o: { x: H1 } },
			{ h: H1, k: null, v: null, o: {} },
			{ h: null, k: H2, v: 2, o: { x: null } },
			{ h: H2, k: H0, v: 2, o: { x: H2 } }
		]
	},
	{
		name: 'before-flush',
		spec: [LISTENER, UPDATE],
		description: 'The listener of an event attribute calls the handler that the expression gives when it is called, also before the effects of a state change have run',
		template: '<box onping={h} onpongcapture={v ? k : null}><leaf onping={o.x}></leaf></box><Child p={h} />',
		comps: { Child: { props: { p: null }, template: '<in-A onping={p}></in-A>' } },
		flush: false,
		steps: [
			{ h: H0, k: H1, v: 1, o: { x: null } },
			{ h: H1, k: H1, v: 0, o: { x: H0 } },
			{ h: null, k: H2, v: 2, o: { x: H1 } },
			{ h: H2, k: H3, v: 1, o: {} }
		]
	},
	{
		name: 'spread-update',
		spec: [SPREAD, ARGUMENTS],
		description: 'A property of a spread adds a listener when it has a handler, keeps it when the handler changes, and removes it, with the same arguments, when it becomes null or undefined or disappears; it adds a new one when it has a handler again',
		template: '<box {...o}></box><box {...o} a={v} {...w}></box>',
		steps: [
			{ v: 1, o: { onping: H0, onpingcapture: null, onpong: undefined }, w: { onping: undefined } },
			{ v: 2, o: { onping: H1, onpingcapture: H0, onpong: H1 }, w: {} },
			{ v: 2, o: { onpingcapture: H2, onpong: null }, w: { onpong: H3 } },
			{ v: 2, o: null, w: { onping: H0 } },
			{ v: 3, o: { onpong: H2, onping: H2, onpingcapture: H2 }, w: null },
			{ v: 3, o: { onping: H2, onpingcapture: H2, onpong: H2 }, w: null }
		]
	},
	{
		name: 'spread-merge',
		spec: [SPREAD, LISTENER],
		description: 'On an element with a spread attribute, event attributes and spread properties with the same name are one property, whose last value in source order is the handler: a nullish last value removes the listener, also when it is that of an event attribute',
		template: '<box onping={h} {...o}></box><box {...o} onping={h}></box><box {...o} onping={h} {...w}></box><box onping={h}></box>',
		steps: [
			{ h: H0, o: { onping: H1 }, w: {} },
			{ h: H0, o: { onping: null }, w: { onping: H2 } },
			{ h: null, o: { onping: H1 }, w: { onping: H3 } },
			{ h: null, o: {}, w: {} },
			{ h: H1, o: {}, w: { onping: null } }
		]
	},
	{
		name: 'dynamic-element',
		spec: [SPREAD],
		description: 'The event attributes of svelte:element are merged as with a spread attribute, and another tag gives a new element with new listeners, without a removal',
		template: '<svelte:element this={t} onping={h} onpongcapture={k}><box onping={k}></box></svelte:element>',
		steps: [
			{ t: 'one', h: H0, k: null },
			{ t: 'one', h: null, k: H1 },
			{ t: 'two', h: H1, k: H1 },
			{ t: null, h: H2, k: H1 },
			{ t: 'two', h: H2, k: null }
		]
	},
	{
		name: 'destroy-blocks',
		spec: [DESTROY, LISTENER, SPREAD],
		description: 'No listener is removed when a block, a component or a whole item is destroyed, at any depth, with and without a spread attribute, and also when a handler becomes nullish in the same update; new content has new listeners',
		template: '{#if v}<box onping={h}><video onplay={h} {...o}></video>{#key k}<leaf {...o}></leaf>{/key}</box>{:else}<other onping={h}></other>{/if}{#each xs as x (x)}<item onping={h} a={x}><leaf {...o}></leaf></item>{/each}{#if v}<Child p={h} q={o}><b onping={k}></b></Child>{/if}',
		comps: { Child: SLOT },
		steps: [
			{ v: 1, h: H0, k: H1, o: { onpong: H1 }, xs: [1, 2, 3] },
			{ v: 1, h: H1, k: H2, o: { onpong: H2 }, xs: [3, 1] },
			{ v: 0, h: H1, k: H2, o: {}, xs: [] },
			{ v: 2, h: null, k: null, o: { onpong: H0 }, xs: [2, 1] },
			null
		]
	},
	{
		name: 'keyed-move',
		spec: [LISTENER, UPDATE, DESTROY],
		description: 'The items of an each block keep their elements and listeners when they move, and each listener calls the handler of its item now',
		template: '{#each xs as x (x.id)}<item onping={x.f} {...x.o}></item><item onpong={x.f}></item>{/each}',
		steps: [
			{ xs: [{ id: 1, f: H0, o: {} }, { id: 2, f: H1, o: { onfoo: H1 } }, { id: 3, f: null, o: null }] },
			{ xs: [{ id: 3, f: H2, o: { onping: H1 } }, { id: 1, f: H1, o: { onfoo: H0 } }, { id: 2, f: null, o: null }] },
			{ xs: [{ id: 2, f: H3, o: null }, { id: 4, f: H0, o: null }] },
			{ xs: [] }
		]
	},
	{
		name: 'crossings',
		spec: [LISTENER, CAPTURE, SPREAD, DESTROY, ON],
		description: 'The listeners of an element are added with the renderer of the component that the element is written in, on both sides of crossings and in snippets, and are not removed when a crossing is destroyed',
		template: '<box onping={h}></box><Other p={h} q={o}><b onping={h} {@attach f}></b></Other><Dom p={k}><b {...o}></b></Dom>{#if v}<Other p={k} />{/if}',
		comps: {
			Other: { r: 'b', props: SLOT.props, template: '<ot-A onclickcapture={p} {...q}></ot-A>{@render children?.()}<Back {p} />' },
			Back: { props: { p: null }, template: '<back onping={p}></back>' },
			Dom: { r: 'dom', props: SLOT.props, template: '<p onclick={p}>{@render children?.()}</p><Back {p} />' }
		},
		steps: [{ h: H0, k: H1, v: 1, o: { onpong: H2 }, f: user(0) }, { h: H1, k: null, v: 0, o: {}, f: user(1) }, { h: H1, k: H2, v: 1, o: { onpong: H1 }, f: user(1) }, null]
	},
	{
		name: 'mount-in-dom',
		spec: [LISTENER, DESTROY],
		description: 'A custom renderer component that is mounted in the DOM adds its listeners with its own renderer',
		mount: 'dom',
		r: 'b',
		template: '<box onclick={h}></box>{#if v}<box {...o} {@attach f}></box>{/if}',
		steps: [{ h: H0, v: 1, o: { onclick: H1 }, f: user(1) }, { h: H1, v: 0, o: {}, f: user(1) }, null]
	},
	{
		name: 'on-attachments',
		spec: [ON, DESTROY, ARGUMENTS],
		description: 'on() in an attachment adds a listener with the renderer, its function removes it with the same arguments; another attachment is torn down and the new one runs, and the destruction of the element removes only the listeners that the teardowns remove',
		template: '<box onping={h} {@attach f} {@attach g}></box>{#if v}<box {...o} {@attach g}><leaf onping={h} {@attach f}></leaf></box>{/if}',
		steps: [
			{ h: H0, v: 1, o: { onping: H1 }, f: user(0), g: user(1) },
			{ h: H1, v: 1, o: {}, f: user(2), g: user(1) },
			{ h: H1, v: 1, o: { onping: H2 }, f: user(3), g: user(0) },
			{ h: H1, v: 0, o: { onping: H2 }, f: user(0), g: null },
			{ h: null, v: 1, o: { onping: H2 }, f: user(0), g: user(3) },
			null
		]
	},
	{
		name: 'on-actions',
		spec: [ON, DESTROY],
		description: 'on() in an action adds a listener with the renderer when the element is created, and is not called again when state changes; the destroy method removes it',
		template: '<box use:f onping={h} use:g></box>{#each xs as x (x)}<item {...o} use:f></item>{/each}',
		steps: [
			{ h: H0, o: { onping: H1 }, f: user(0), g: user(2), xs: [1, 2] },
			{ h: H1, o: {}, f: user(1), g: user(2), xs: [2, 3] },
			{ h: H1, o: { onb: H0 }, f: user(1), g: user(3), xs: [3] },
			null
		]
	}
];

/* ------------------------------------------------------------------ contexts */

/** Handlers as lists of operations on four signals; the callers read the signals `reads`. */
const PROGRAMS = [
	{ reads: [0], handler: [['read', 1], ['write', 2, 5], ['read', 2], ['tracking', 3]] },
	{ reads: [], handler: [['read', 0], ['read', 1]] },
	{ reads: [1, 0], handler: [['write', 2, 'x'], ['effect'], ['write', 3, 1]] },
	{ reads: [1], handler: [['read', 1], ['tracking', 2], ['write', 0, null]] }
];
const CONTEXTS = [
	{ name: 'context-effect', in: 'effect', description: 'A handler that the renderer calls synchronously from an effect runs outside a reactive context: what it reads is no dependency of the effect, $effect.tracking() is false, and $effect throws effect_orphan; the effect then goes on with its own context' },
	{ name: 'context-derived', in: 'derived', description: 'A handler that the renderer calls synchronously from a derived can write state, and what it reads is no dependency of the derived' },
	{ name: 'context-none', in: 'none', description: 'A handler that the renderer calls from outside any reaction has no reactive context' }
];

function contextFiles(c, results) {
	const rows = PROGRAMS.map((p, i) => {
		const r = results[i];
		if (r.calls !== 1 || r.effects !== 0) throw new Error(`${c.name}: one call and no effect`);
		return `\t{ reads: ${js(p.reads)}, handler: ${js(p.handler)}, vals: [${r.vals.map(modelCode).join(', ')}], deps: ${js(r.deps)}, error: ${js(r.error)} }`;
	});
	return {
		'renderer.js': HARNESS.replace("import { log, THIS, ARGS } from './functions.js';\n", 'const log = [], THIS = null, ARGS = [];\n').replace('/** Whether the options are', "/** Calls the listener of the first element, as a renderer could at any time. */\nexport const fire = () => calls.find((c) => c.op === 'add').listener();\n/** Forgets the calls. */\nexport const forget = () => (calls = []);\n\n/** Whether the options are"),
		'a.js': `import { make } from './renderer.js';\nexport default make(0);\n`,
		'cells.svelte.js': `class Cell {\n\tvalue = $state.raw(0);\n}\n/** The signals. */\nexport const cells = Array.from({ length: 4 }, () => new Cell());\n/** A handler from a list of operations. */\nexport const handler = (ops) => () => {\n\tfor (const [op, cell, value] of ops) {\n\t\tif (op === 'read') cells[cell].value;\n\t\telse if (op === 'write') cells[cell].value = value;\n\t\telse if (op === 'tracking') cells[cell].value = $effect.tracking();\n\t\telse if (op === 'effect') $effect(() => {});\n\t}\n};\n`,
		'Scene.svelte': `<svelte:options customRenderer="./a.js" />
<script>
	import { cells, handler } from './cells.svelte.js';
	import { fire } from './renderer.js';
	let { kind, reads, ops } = $props();
	let runs = 0;
	let error = null;
	/** Reads signals, then makes the renderer call the listener. */
	function caller() {
		runs += 1;
		for (const cell of reads) cells[cell].value;
		try {
			fire();
		} catch (e) {
			error = /[a-z]+_[a-z_]+/.exec(e.message)[0];
		}
	}
	const derived = $derived.by(() => (caller(), runs));
	if (kind === 'effect') $effect(caller);
	export function run() {
		if (kind === 'derived') derived;
		if (kind === 'none' && runs === 0) caller();
		return { runs, error };
	}
</script>
<box onping={handler(ops)}></box>
`,
		'main.svelte.js': `import * as svelte from 'svelte';\nimport Scene from './Scene.svelte';\nimport renderer from './a.js';\nexport { cells } from './cells.svelte.js';\nexport { forget } from './renderer.js';\nexport { svelte, Scene, renderer };\n`,
		'test.js': testFile({ ...c, spec: [ARGUMENTS] }, `		const { svelte, Scene, renderer, cells, forget } = module;
		for (const { reads, handler, vals, deps, error } of programs) {
			for (const cell of cells) cell.value = 0;
			forget();
			const props = { kind: ${js(c.in)}, reads, ops: handler };
			const instance = svelte.mount(Scene, { target: renderer.createFragment(), renderer, props });
			flushSync();
			const first = instance.run();
			assert.equal(first.runs, 1, 'the caller ran once');
			assert.equal(first.error, error, 'the exception');
			assert.deepEqual(cells.map((c) => c.value), vals, 'the signals');
			cells.forEach((cell, i) => {
				const { runs } = instance.run();
				cell.value = 'new';
				flushSync();
				assert.equal(instance.run().runs > runs, deps.includes(i), 'signal ' + i + ' is a dependency of the caller');
			});
			svelte.unmount(instance);
		}
`).replace('export default', `const programs = [\n${rows.join(',\n')}\n];\n\nexport default`)
	};
}

/* ------------------------------------------------------------------ programs that call on() anywhere */

// The code of a program is a list of operations: `on` and `off` as above, but with the number of an element;
// `["under", renderer, code]`, a mount of a component of the renderer whose script is the code;
// `["child", renderer, code]`, the same as a child in the template of the component, so the last operation of a
// script; `["effect", code]`. A turn is `["code", code]` or `["effect", i]`, a run of the i-th effect.
const at = (x, type, h, opts) => ['on', x, type, h, opts];
const under = (r, ...ops) => ['under', r, ops];
const childOf = (r, ...ops) => ['child', r, ops];
const effect = (...ops) => ['effect', ops];

/** What a program did so far: the renderers of the calls of `on`, and the effects. */
class Sim {
	ons = [];
	effects = [];
	run(ops, r) {
		for (const [op, a, b] of ops) {
			if (op === 'on') {
				if (r === 'dom') throw new Error('on() while no custom renderer is current is undefined');
				this.ons.push(r);
			} else if (op === 'off') {
				if (this.ons[a] !== r) throw new Error('the reference defect: the renderer of this on() is not current');
			} else if (op === 'effect') this.effects.push([r, a]);
			else this.run(b, a);
		}
	}
	turn([kind, x]) {
		if (kind === 'code') this.run(x, 'dom');
		else this.run(this.effects[x][1], this.effects[x][0]);
	}
}

const PROGRAM = [
	[
		'code',
		[
			under(
				'a',
				at(0, 'ping', H0),
				under('b', at(0, 'ping', H1, { capture: true }), effect(off(1), at(1, 'Pong', H2, {}))),
				at(1, 'x', H3, { once: true }),
				off(0),
				effect(at(2, 'y', H0), under('b', at(2, 'z', H1), effect(at(0, 'late', H2)))),
				childOf('dom', effect(under('a', at(1, 'in-dom-effect', H3))), under('b', at(1, 'in-dom', H2)))
			)
		]
	],
	['effect', 1],
	['effect', 2],
	['effect', 0],
	['code', [under('b', at(2, 'again', H0, { passive: true }), childOf('a', at(2, 'child', H1), effect(off(2)), childOf('b', at(0, 'grandchild', H2))))]],
	['effect', 4],
	['effect', 3]
];

/** A random program, whose code is generated in the order in which it runs. */
function randomProgram(rng) {
	const sim = new Sim();
	// `limit`: the code of an effect only calls functions that `on` returned before the effect was created
	const gen = (r, d, limit, script) => {
		const ops = [];
		const now = limit === Infinity;
		for (let n = rng.int(1, 4); n > 0; n--) {
			const mine = sim.ons.flatMap((x, i) => (x === r && i < limit ? [i] : []));
			const kind = rng.pick(r === 'dom' ? ['under', 'effect'] : ['on', 'on', 'on', 'off', 'under', 'effect']);
			if (kind === 'on') {
				ops.push(at(rng.int(0, 2), rng.pick(['ping', 'Pong', 'a-b']), rng.pick([H0, H1, H2, H3]), rng.pick([undefined, {}, { capture: true }, { once: 1, passive: false }])));
				if (now) sim.ons.push(r);
			} else if (kind === 'off' && mine.length) ops.push(off(rng.pick(mine)));
			else if (kind === 'under' && d > 0) {
				const to = rng.pick(['a', 'b']);
				ops.push(under(to, ...gen(to, d - 1, limit, true)));
			} else if (kind === 'effect' && d > 0) {
				const body = gen(r, d - 1, Math.min(limit, sim.ons.length), false);
				ops.push(effect(...body));
				if (now) sim.effects.push([r, body]);
			}
		}
		if (script && d > 0 && rng.chance(0.4)) {
			const to = rng.pick(['a', 'b', 'dom']);
			ops.push(childOf(to, ...gen(to, d - 1, limit, true)));
		}
		return ops;
	};
	const turns = [];
	const left = [];
	for (let n = 0; n < 7; n++) {
		const seen = sim.effects.length;
		if (n === 0 || (!left.length && n < 4)) {
			const to = rng.pick(['a', 'b']);
			turns.push(['code', [under(to, ...gen(to, 3, Infinity, true))]]);
		} else if (left.length) {
			const turn = ['effect', left.splice(rng.int(0, left.length - 1), 1)[0]];
			turns.push(turn);
			sim.turn(turn);
		}
		for (let i = seen; i < sim.effects.length; i++) left.push(i);
	}
	return turns;
}

/** Code as the input of the model: a child is content of its renderer. */
const codeModel = (ops) =>
	ops.map(([op, a, b, h, o]) => {
		if (op === 'on') return ['on', a, b, toModel(h), toModel(o)];
		if (op === 'off') return ['off', a];
		if (op === 'effect') return ['effect', codeModel(a)];
		return ['under', RENDERERS[a], codeModel(b)];
	});
/** Code as source text. */
const codeSource = (ops) =>
	`[${ops
		.map(([op, a, b, h, o]) => {
			if (op === 'on') return `['on', ${a}, ${js(b)}, ${code(h)}${o === undefined ? '' : ', ' + code(o)}]`;
			if (op === 'off') return `['off', ${a}]`;
			if (op === 'effect') return `['effect', ${codeSource(a)}]`;
			return `[${js(op)}, ${js(a)}, ${codeSource(b)}]`;
		})
		.join(', ')}]`;

function programFiles(c, results) {
	const rows = c.programs.map((turns, i) => {
		const sim = new Sim();
		const lines = turns.map((turn, j) => {
			sim.turn(turn);
			const r = results[i][j];
			if (r.effects !== sim.effects.length) throw new Error(`${c.name}: the number of effects`);
			const calls = r.calls.map(([rd, x, [op, type, o, l]]) => `[${[js(rd), js(op), x, js(type), modelCode(o.given), l[2]].join(', ')}]`);
			const attached = r.attached.map(([l, { log, error }]) => {
				if (log.length !== 1 || error !== null) throw new Error('one handler');
				return `[${l[2]}, ${log[0][0].n}]`;
			});
			return `\t\t{ ${turn[0] === 'code' ? `code: ${codeSource(turn[1])}` : `effect: ${turn[1]}`}, calls: [${calls.join(', ')}], attached: [${attached.join(', ')}] }`;
		});
		return `\t[\n${lines.join(',\n')}\n\t]`;
	});
	const component = (r) => `${optionsOf({ r })}<script>
	import { exec } from './program.svelte.js';
	let { ops } = $props();
	const child = exec(ops);
</script>
{#if child}<child.Component ops={child.ops} />{/if}
`;
	return {
		'renderer.js': HARNESS + '\n/** The calls since the last call of this function. */\nexport const take = () => calls.splice(0);\n',
		'functions.js': FUNCTIONS,
		'a.js': `import { make } from './renderer.js';\nexport default make(0);\n`,
		'b.js': `import { make } from './renderer.js';\nexport default make(1);\n`,
		'A.svelte': component('a'),
		'B.svelte': component('b'),
		'Dom.svelte': component('dom'),
		'program.svelte.js': `import { mount, untrack } from 'svelte';
import { on } from 'svelte/events';

/** The components and renderers by name. */
export const COMPONENTS = {};
export const ELEMENTS = [0, 1, 2].map((n) => ({ type: 'element', name: 'element ' + n }));

class Cell {
	value = $state.raw(0);
}
let offs = [];
let effects = [];
export function reset() {
	offs = [];
	effects = [];
}
/** Makes the i-th effect run its code. */
export const start = (i) => (effects[i].value += 1);

/** Runs code; its result is what the component renders in its template. */
export function exec(ops) {
	for (const [op, a, b, ...rest] of ops) {
		if (op === 'on') offs.push(on(ELEMENTS[a], b, ...rest));
		else if (op === 'off') offs[a]();
		else if (op === 'child') return { Component: COMPONENTS[a].Component, ops: b };
		else if (op === 'under') {
			const { Component, renderer } = COMPONENTS[a];
			mount(Component, { target: renderer.createFragment(), renderer, props: { ops: b } });
		} else {
			const cell = new Cell();
			let done = false;
			effects.push(cell);
			$effect(() => {
				if (cell.value === 0 || done) return;
				done = true;
				untrack(() => exec(a));
			});
		}
	}
	return null;
}
`,
		'programs.js': `import { F } from './functions.js';

/**
 * Programs as lists of turns: code, or a run of an effect; the listener calls that it makes,
 * \`[renderer, op, element, type, options, listener]\`; and the listeners after it with their handlers.
 */
export const programs = [\n${rows.join(',\n')}\n];
`,
		'main.svelte.js': `import A from './A.svelte';
import B from './B.svelte';
import Dom from './Dom.svelte';
import a from './a.js';
import b from './b.js';
import { COMPONENTS } from './program.svelte.js';
Object.assign(COMPONENTS, { a: { Component: A, renderer: a }, b: { Component: B, renderer: b }, dom: { Component: Dom } });
export { exec, start, reset, ELEMENTS } from './program.svelte.js';
export { take } from './renderer.js';
export { log, THIS, ARGS } from './functions.js';
export { programs } from './programs.js';
`,
		'test.js': testFile({ ...c, spec: [ON, ARGUMENTS] }, `		const { exec, start, reset, take, programs, ELEMENTS, log, THIS, ARGS } = module;
		programs.forEach((turns, p) => {
			reset();
			const listeners = [];
			turns.forEach((turn, t) => {
				const where = 'program ' + p + ', turn ' + t;
				if (turn.code) exec(turn.code);
				else start(turn.effect);
				flushSync();
				const calls = take();
				assert.deepEqual(
					calls.map((c) => [c.id, c.op, c.element.name, c.type]),
					turn.calls.map(([id, op, x, type]) => [id, op, ELEMENTS[x].name, type]),
					'the calls of ' + where
				);
				turn.calls.forEach(([, op, x, , options, n], i) => {
					const call = calls[i];
					assert.ok(call.element === ELEMENTS[x], 'the element in ' + where);
					if (options === undefined) assert.ok(!call.options?.capture, 'no capture option in ' + where);
					else assert.deepEqual(call.options, options, 'the options in ' + where);
					if (op === 'add') {
						assert.equal(typeof call.listener, 'function', 'a function in ' + where);
						assert.ok(!listeners.includes(call.listener), 'a listener of its own in ' + where);
						listeners[n] = call.listener;
					} else assert.ok(call.listener === listeners[n], 'the listener that was added in ' + where);
				});
				for (const [n, handler] of turn.attached) {
					log.length = 0;
					listeners[n].apply(THIS, ARGS);
					assert.deepEqual(log.map((c) => c[0]), [handler], 'the handler of listener ' + n + ' after ' + where);
					assert.ok(log[0][1] === THIS, 'the this value');
					assert.ok(log[0][2].length === ARGS.length && ARGS.every((x, i) => x === log[0][2][i]), 'the arguments');
				}
			});
		});
`)
	};
}

/* ------------------------------------------------------------------ random templates */

const VALUES_OF = {
	h: [H0, H1, null, undefined],
	k: [H1, H2, null],
	v: [0, 1, 2],
	o: [{}, null, { onping: H1 }, { onping: H2, onclickcapture: H0 }, { onping: null, onclick: H3 }, { onclickcapture: undefined, a: 1 }],
	w: [{}, { onclick: H0 }, { onping: H3 }, { onclick: null, onping: undefined }],
	f: [user(0), user(1), user(2), null],
	g: [user(1), user(3)],
	t: ['dyn', 'dyn', 'other'],
	xs: [[], [1], [2, 1], [1, 2, 3]]
};

function randomCase(rng, i) {
	const attributes = () => {
		const items = [];
		const spread = rng.chance(0.45);
		// a falsy handler that is not nullish is not used in a merged object (see the header)
		const handler = () => rng.pick(['h', 'k', 'v ? h : null', ...(spread ? [] : ['v && k'])]);
		for (const n of ['onping', 'onclick', 'onclickcapture', 'onPing']) if (rng.chance(0.3)) items.push(`${n}={${handler()}}`);
		if (spread) items.splice(rng.int(0, items.length), 0, rng.pick(['{...o}', '{...w}']));
		if (spread && rng.chance(0.3)) items.push('{...w}');
		if (rng.chance(0.3)) items.push(rng.pick(['{@attach f}', '{@attach g}', 'use:g', 'use:f']));
		return items.map((x) => ' ' + x).join('');
	};
	const nodes = (d) => Array.from({ length: rng.int(1, 2) }, () => node(d)).join('');
	const node = (d) => {
		if (d === 0) return `<leaf${attributes()}></leaf>`;
		const inner = () => nodes(d - 1);
		switch (rng.int(0, 8)) {
			case 0:
			case 1:
				return `<box${attributes()}>${inner()}</box>`;
			case 2:
				return `{#if v}${inner()}{:else}${inner()}{/if}`;
			case 3:
				return `{#each xs as x (x)}${nodes(d - 1)}{/each}`;
			case 4:
				return `{#key k}${inner()}{/key}`;
			case 5:
				return `<svelte:element this={t}${attributes().replaceAll('v && k', 'k')}>${inner()}</svelte:element>`;
			default:
				return `<${rng.pick(['Same', 'Other', 'Dom'])} p={${rng.pick(['h', 'k'])}} q={${rng.pick(['o', 'w'])}}>${inner()}</$>`.replace(/<(\w+)(.*)<\/\$>$/s, '<$1$2</$1>');
		}
	};
	const state = () => Object.fromEntries(Object.keys(VALUES_OF).map((v) => [v, rng.pick(VALUES_OF[v])]));
	return {
		name: `random-${String(i + 1).padStart(2, '0')}`,
		spec: [LISTENER, CAPTURE, ARGUMENTS, UPDATE, SPREAD, DESTROY, ON],
		description: 'A random template with event attributes, spreads, actions and attachments in blocks and components of three renderers, and changes of its state',
		template: nodes(3) + nodes(2),
		mount: rng.pick(['a', 'a', 'b', 'dom']),
		comps: { Same: SLOT, Other: { ...SLOT, r: 'b' }, Dom: { ...SLOT, r: 'dom', template: '<p>{@render children?.()}</p>' } },
		steps: [state(), state(), state(), state(), null]
	};
}

if (fuzz) cases.length = 0;
const RANDOM = fuzz ? option('--runs', 200) : 6;
for (let seed = option('--seed', 7), i = 0; i < RANDOM; seed++) {
	const c = randomCase(rngOf(seed), i);
	// a small template tests little, and a large one is hard to read
	if (c.template.length < 200 || c.template.length > 700) continue;
	cases.push(c);
	i++;
}

/* ------------------------------------------------------------------ output */

const sources = cases.flatMap((c) => [scene(c), ...childrenOf(c).map(([, x]) => child(x))]);
const asts = await parse(sources);

/** Moves all positions, so that the components of a program have different ones. */
function shift(node, by) {
	if (Array.isArray(node)) return node.map((x) => shift(x, by));
	if (!node || typeof node !== 'object') return node;
	const out = {};
	for (const [k, v] of Object.entries(node)) out[k] = (k === 'start' || k === 'stop') && typeof v === 'number' ? v + by : shift(v, by);
	return out;
}

let next = 0;
const inputs = cases.map((c) => {
	let offset = 0;
	const comps = [['Scene', c], ...childrenOf(c)].map(([name, x]) => {
		const component = shift(asts[next], offset);
		offset += sources[next++].length + 1;
		return { name, props: Object.entries(x.props ?? {}), renderer: RENDERERS[x.r ?? 'a'], namespace: 'html', component, stop: offset };
	});
	return {
		comps,
		mount: RENDERERS[c.mount ?? c.r ?? 'a'],
		users: USERS.map(({ run, tear }, n) => [10 + n, [run.map((o) => (o[0] === 'on' ? ['on', o[1], toModel(o[2]), toModel(o[3])] : o)), tear]]),
		this: 'this',
		args: [1, 'a'],
		steps: c.steps.map((s) => [s && Object.entries(s).map(([k, v]) => [k, toModel(v)]), []])
	};
});
const contexts = fuzz ? [] : CONTEXTS;
const programRng = rngOf(option('--seed', 7));
const programCases = [
	...(fuzz ? [] : [{ name: 'on-current', description: 'on() in the script of a component and in an effect uses the renderer that is current there, also in content of another renderer inside, and the function that it returns removes the listener with the same renderer and arguments', programs: [PROGRAM] }]),
	{ name: 'on-current-random', description: 'Random programs that call on() and the functions that it returns in components of two renderers, in effects and in DOM components', programs: Array.from({ length: fuzz ? RANDOM : 20 }, () => randomProgram(programRng)) }
];
const programInputs = programCases.flatMap((c) =>
	c.programs.map((turns) => ({ program: turns.map(([kind, x]) => [kind, kind === 'code' ? codeModel(x) : x]), this: 'this', args: [1, 'a'] }))
);
const results = model([...inputs, ...contexts.flatMap((c) => PROGRAMS.map((p) => ({ context: true, in: c.in, signals: 4, ...p }))), ...programInputs]);

/** @type {Map<string, string>} */
const output = new Map();
cases.forEach((c, i) => {
	for (const [f, s] of Object.entries(files(c, results[i]))) output.set(`${c.name}/${f}`, s);
});
contexts.forEach((c, i) => {
	const at = cases.length + i * PROGRAMS.length;
	for (const [f, s] of Object.entries(contextFiles(c, results.slice(at, at + PROGRAMS.length)))) output.set(`${c.name}/${f}`, s);
});
let nextProgram = cases.length + contexts.length * PROGRAMS.length;
for (const c of programCases) {
	const of = results.slice(nextProgram, (nextProgram += c.programs.length));
	for (const [f, s] of Object.entries(programFiles(c, of))) output.set(`${c.name}/${f}`, s);
}

if (check) {
	const existing = fs.existsSync(OUT)
		? fs
				.readdirSync(OUT, { recursive: true })
				.map((f) => String(f).split(path.sep).join('/'))
				.filter((f) => fs.statSync(path.join(OUT, f)).isFile())
		: [];
	const problems = [];
	for (const [f, s] of output) {
		if (!existing.includes(f)) problems.push('missing: ' + f);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== s) problems.push('different: ' + f);
	}
	for (const f of existing) if (!output.has(f)) problems.push('extra: ' + f);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${path.relative(ROOT, OUT)} is up to date (${output.size} files)`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, s] of output) {
		const file = path.join(OUT, f);
		fs.mkdirSync(path.dirname(file), { recursive: true });
		fs.writeFileSync(file, s);
	}
	console.log(`wrote ${cases.length + contexts.length + programCases.length} tests to ${path.relative(ROOT, OUT)}`);
}
