#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-22-custom-renderers-09 from the Lean
 * model of formal/lean/SvelteElements/Pkg22CustomRenderers09*.lean (Annex D.12): the entry points that create a root
 * instance, with renderers, and the contexts of the instances.
 *
 *   node tools/lean-packages/22-custom-renderers-09.js [--check] [--model <svelte-model>]
 *
 * A test has one component and several runs. A run creates a root instance with an entry point (`mount`,
 * `createClassComponent`, `new`, a custom element) and does some operations with it: calls of exports, new props,
 * component events, flushes, the destruction. After the creation and after every operation it compares with the model:
 *
 * - the exception;
 * - the console: what scripts and effects logged, what exports returned, and the calls of listeners;
 * - the calls of `embed` and `host`, with the host and the guest;
 * - the tree of the target, with the renderer of every node;
 *
 * and at the end the entries of the `Map` that was the `context` option. A run can be made by the script of a component of another
 * renderer, which has context entries of its own; its own content shows that its renderer is current again.
 *
 * Every operation of a renderer throws when it gets a node of another renderer.
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '22-custom-renderers-09';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const args = process.argv.slice(2);
const option = (name, value) => (args.includes(name) ? args[args.indexOf(name) + 1] : value);
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-' + KEY);
const check = args.includes('--check');
const BIN = path.resolve(option('--model', process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model')));

/** @param {any[]} inputs */
function model(inputs) {
	const res = spawnSync(BIN, ['elements-pkg-' + KEY], { cwd: ROOT, input: JSON.stringify(inputs), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.error ?? ''} ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	const out = JSON.parse(res.stdout);
	inputs.forEach((x, i) => {
		if (!out[i].steps) throw new Error(`model: ${JSON.stringify(out[i])} for ${JSON.stringify(x).slice(0, 600)}`);
	});
	return out;
}

/** The renderers: `[id, embed, host]`. `wrapper` is a copy of the object `a`. */
const RENDERERS = { dom: null, a: [0, true, true], z: [1, true, true], embed: [2, true, false], host: [3, false, true], bare: [4, false, false], wrapper: [5, true, true] };

const RECORD = `import { mount, unmount } from 'svelte';
import { createClassComponent } from 'svelte/legacy';
import { createRenderer } from 'svelte/renderer';

/** The console, the calls of \`embed\` and \`host\` since the last check, and all crossings. */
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

/** Answers a call of \`embed\` or \`host\`. */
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
		// an implementation may add delegated listeners to the target of \`new\` (Annex E)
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
 * One run. \`renderers\` has the renderers by their names, \`propsOf\` makes a props object whose properties are state, and \`Outer\`
 * has, for the renderers that the run needs around it, a component that calls its prop \`go\`.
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
`;

/* ------------------------------------------------------------------ programs */

const v = (x) => ['var', x];
const cat = (...xs) => xs.reduceRight((b, a) => ['cat', a, b]);
const text = (e) => ['text', e];
const el = (name, ...kids) => ['el', name, kids];
const when = (e, ...kids) => ['if', e, kids];
/** A component of the renderer `r`: its script, its attributes and its template. */
const comp = (name, r, script, ats, ...kids) => ['comp', name, r, script, Object.entries(ats), kids];
/** In the template of a component: a snippet of the component around it, which has the renderer `r`, is rendered here with arguments. The
 * model reads it as a component with the empty script (`snippet_context`). */
const snip = (name, r, args, ...kids) => ['snip', name, r, Object.entries(args), kids];
const kid = (t) => (typeof t === 'string' ? text(t) : t);

/** The template as the model reads it. */
const plain = (t) => {
	t = kid(t);
	if (t[0] === 'el') return ['el', t[1], t[2].map(plain)];
	if (t[0] === 'if') return ['if', t[1], t[2].map(plain)];
	if (t[0] === 'comp') return ['comp', t[1], RENDERERS[t[2]], t[3], t[4], t[5].map(plain)];
	if (t[0] === 'snip') return ['comp', t[1], RENDERERS[t[2]], [], t[3], t[4].map(plain)];
	return t;
};

const js = (x) => JSON.stringify(x);

/** The files of the components of a program. */
function sources([rootName, rootR, rootProps, rootScript, rootBody], head = '') {
	/** @type {Record<string, string>} */
	const files = {};
	/** Returns the snippets that the component around it has to give. */
	const component = (name, r, props, script, body, attribute) => {
		const given = [];
		const svelte = new Set();
		const record = new Set();
		const imports = new Set();
		const ex = (e) => {
			if (typeof e === 'string') return `'${e}'`;
			if (e[0] === 'var') return e[1];
			record.add('cat');
			return `cat(${ex(e[1])}, ${ex(e[2])})`;
		};
		const uses = (set, x) => (set.add(x), x);
		const lines = script.map(([k, a, b, c]) => {
			switch (k) {
				case 'state':
					return `let ${a} = $state(${ex(b)});`;
				case 'get':
					return `const ${a} = ${uses(svelte, 'getContext')}('${b}');`;
				case 'set':
					return `${uses(svelte, 'setContext')}('${a}', ${ex(b)});`;
				case 'log':
					return `${uses(record, 'log')}(${ex(a)});`;
				case 'effect':
					return `$effect(() => ${uses(record, 'log')}(${ex(a)}));`;
				case 'exVal':
					return `export const ${a} = ${ex(b)};`;
				case 'exSet':
					return `export function ${a}() {\n\t\t${b} = ${ex(c)};\n\t}`;
				case 'exGet':
					return `export function ${a}() {\n\t\treturn ${ex(b)};\n\t}`;
				case 'exFire':
					uses(svelte, 'createEventDispatcher');
					return `const dispatch = createEventDispatcher();\n\texport function ${a}() {\n\t\tdispatch('${b}', ${ex(c)});\n\t}`;
				case 'fail':
					return `throw new Error('${a}');`;
			}
			throw new Error(k);
		});
		const nodes = (kids) => kids.map((t) => node(kid(t))).join('');
		const node = (t) => {
			switch (t[0]) {
				case 'text':
					return typeof t[1] === 'string' ? t[1] : `{${ex(t[1])}}`;
				case 'el':
					return `<${t[1]}>${nodes(t[2])}</${t[1]}>`;
				case 'if':
					return `{#if ${ex(t[1])}}${nodes(t[2])}{/if}`;
				case 'comp':
					imports.add(`import ${t[1]} from './${t[1]}.svelte';`);
					if (files[t[1] + '.svelte'] !== undefined) throw new Error('two components ' + t[1]);
					files[t[1] + '.svelte'] = '';
					const snippets = component(t[1], t[2], t[4].map(([p]) => p), t[3], t[5], '').map(([, name, of, args, kids]) => {
						if (of !== r) throw new Error('the snippet ' + name + ' belongs to another renderer');
						return `{#snippet ${name}(${args.map(([p]) => p).join(', ')})}${nodes(kids)}{/snippet}`;
					});
					const tag = `<${t[1]}${t[4].map(([p, e]) => ` ${p}={${ex(e)}}`).join('')}`;
					return snippets.length ? `${tag}>${snippets.join('')}</${t[1]}>` : tag + ' />';
				case 'snip':
					given.push(t);
					return `{@render ${t[1]}(${t[3].map(([, e]) => ex(e)).join(', ')})}`;
			}
			throw new Error(t[0]);
		};
		const template = nodes(body);
		props = [...props, ...given.map(([, name]) => name)];
		const all = [
			...(svelte.size ? [`import { ${[...svelte].sort().join(', ')} } from 'svelte';`] : []),
			...(record.size ? [`import { ${[...record].sort().join(', ')} } from './record.js';`] : []),
			...[...imports].sort(),
			...(props.length ? [`let { ${props.join(', ')} } = $props();`] : []),
			...lines
		];
		const renderer = r === 'dom' ? '' : ` customRenderer="./${r}.js"`;
		const options = attribute || renderer ? `<svelte:options${attribute}${renderer} />\n` : '';
		files[name + '.svelte'] = `${options}${all.length ? `<script>\n${all.map((l) => `\t${l}\n`).join('')}</script>\n` : ''}${template}\n`;
		return given;
	};
	component(rootName, rootR, rootProps, rootScript, rootBody, head);
	return files;
}

/**
 * @typedef {{ what: string, entry: string, renderer?: string, target?: string, anchor?: boolean, props?: Record<string, string>,
 *   context?: [string, string][], outer?: [string, [string, string][]], answers?: any[], ops?: any[][] }} RunOf
 * @typedef {{ name: string, spec: string[], description: string, root: [string, string, string[], any[], any[]], runs: RunOf[], shadow?: boolean }} Case
 */

/** @param {Case} c @param {RunOf} r */
const input = (c, r) => ({
	component: { renderer: RENDERERS[c.root[1]], props: c.root[2], script: c.root[3], body: c.root[4].map(plain) },
	entry: r.entry,
	target: RENDERERS[r.renderer ?? r.target ?? 'dom'],
	renderer: r.renderer ? RENDERERS[r.renderer] : null,
	anchor: !!r.anchor,
	props: Object.entries(r.props ?? {}),
	context: r.context ?? null,
	outer: r.outer ? [RENDERERS[r.outer[0]], r.outer[1]] : null,
	answers: (r.answers ?? []).map((a) => (a.error ? a : { node: a.node, box: ['fragment'], old: [], destroy: true })),
	ops: (r.ops ?? []).map(([k, ...rest]) => (k === 'set' ? [k, Object.entries(rest[0])] : [k, ...rest]))
});

/** The renderer that a node names: the copy of `a` creates nodes of `a`. */
const maker = (r) => (r === RENDERERS.wrapper[0] ? RENDERERS.a[0] : r);
/** The tree of the model as the record shows it. */
const tree = (kids, host) => {
	const out = [];
	for (const k of kids) {
		if (typeof k === 'string') {
			if (typeof out.at(-1) === 'string') out.push(out.pop() + k);
			else out.push(k);
		} else if (k.cross !== undefined) out.push({ cross: k.cross, in: maker(host), node: k.node[1], kids: tree(k.kids, k.cross) });
		else out.push({ el: k.el, r: maker(k.r), kids: tree(k.kids, k.r) });
	}
	return out;
};

/** Whether the test cannot see the state before a flush: a custom element is created in a microtask that a flush follows, and its
 * setters flush; and a constructor that is called while another component is created does not flush by itself. The flush is then
 * a part of the operation before it. */
const joined = (r) => r.entry.startsWith('ce') || (r.outer !== undefined && r.entry !== 'mount');

/** The results of a run, one for the creation and one for every operation. */
function results(c, r, { steps }) {
	const id = (name) => RENDERERS[name]?.[0] ?? 'dom';
	let all = steps.map((s) => ({
		...(s.error === 'renderer_cannot_cross' ? { code: s.error } : { error: s.error }),
		out: s.out,
		opened: s.opened,
		tree: tree(s.tree, id(r.renderer ?? r.target ?? 'dom')),
		...(r.entry.startsWith('ce') && c.shadow ? { shadow: tree(s.shadow, 'dom') } : {})
	}));
	if (joined(r)) {
		all = all.reduce((list, s, i) => {
			if (i === 0 || r.ops?.[i - 1][0] !== 'flush') return [...list, s];
			const last = list.pop();
			return [...list, { ...s, out: [...last.out, ...s.out], opened: [...last.opened, ...s.opened] }];
		}, []);
	}
	return all;
}

const gives = (script) => script.filter(([k]) => k === 'exGet').map(([, n]) => n);

/** The files of a test. @param {Case} c @param {any[]} outs */
function files(c, outs) {
	const ce = c.runs[0].entry.startsWith('ce');
	const api4 = c.runs.some((r) => r.entry === 'new');
	const tag = 'pkg-22-09-' + c.name;
	const head = ce ? ` customElement={{ tag: '${tag}'${c.shadow ? '' : ", shadow: 'none'"} }}` : '';
	/** @type {Record<string, string>} */
	const out = { 'record.js': RECORD, ...sources(c.root, head) };
	const used = new Set([c.root[1]]);
	const walk = (kids) => {
		for (const t of kids) {
			if (typeof t === 'string') continue;
			if (t[0] === 'comp') used.add(t[2]);
			walk({ el: t[2], if: t[2], comp: t[5], snip: t[4] }[t[0]] ?? []);
		}
	};
	walk(c.root[4]);
	const outers = new Set();
	for (const r of c.runs) {
		for (const x of [r.renderer, r.target, r.outer?.[0]]) if (x) used.add(x);
		if (r.outer) outers.add(r.outer[0]);
	}
	if (used.has('wrapper')) used.add('a');
	used.delete('dom');
	for (const r of used) {
		out[r + '.js'] = r === 'wrapper'
			? `import a from './a.js';\n/** A copy of the renderer: another object with the same methods. */\nexport default { ...a, id: ${RENDERERS[r][0]} };\n`
			: `import { make } from './record.js';\nexport default make(${RENDERERS[r].join(', ')});\n`;
	}
	for (const r of outers) {
		out[`Outer_${r}.svelte`] = `${r === 'dom' ? '' : `<svelte:options customRenderer="./${r}.js" />\n`}<script>\n\timport { setContext } from 'svelte';\n\tlet { go, entries } = $props();\n\tfor (const [key, value] of entries) setContext(key, value);\n\tgo();\n</script>\n<outer>outer</outer>\n`;
	}
	const names = [...used].sort();
	out['main.svelte.js'] = [
		`import Component from './${c.root[0]}.svelte';`,
		...[...outers].sort().map((r) => `import Outer_${r} from './Outer_${r}.svelte';`),
		...names.map((r) => `import ${r} from './${r}.js';`),
		"import { run } from './record.js';",
		'',
		'function propsOf(values) {\n\tconst props = $state(values);\n\treturn props;\n}',
		'',
		`const program = { Component, renderers: { dom: null${names.map((r) => ', ' + r).join('')} }, propsOf${outers.size ? `, Outer: { ${[...outers].sort().map((r) => `${r}: Outer_${r}`).join(', ')} }` : ''} };`,
		'export async function test(t, runs) {\n\tfor (const [options, steps, context] of runs) await run(t, program, options, steps, context);\n}\n'
	].join('\n');
	const runs = c.runs.map((r, i) => {
		const io = input(c, r);
		const options = {
			what: r.what,
			entry: r.entry,
			target: r.target ?? 'dom',
			...(r.renderer ? { renderer: r.renderer } : {}),
			...(r.anchor ? { anchor: true } : {}),
			...(r.outer ? { outer: r.outer } : {}),
			...(r.answers ? { answers: r.answers } : {}),
			...(ce ? { tag } : {}),
			props: io.props,
			...(r.context ? { context: r.context } : {}),
			gives: gives(c.root[3]),
			...(joined(r) ? { joined: true } : {}),
			ops: joined(r) ? io.ops.filter(([k]) => k !== 'flush') : io.ops
		};
		const steps = results(c, r, outs[i]);
		return `\t\t\t[\n\t\t\t\t${js(options)},\n\t\t\t\t[\n${steps.map((s) => `\t\t\t\t\t${js(s)}`).join(',\n')}\n\t\t\t\t],\n\t\t\t\t${js(outs[i].context)}\n\t\t\t]`;
	});
	out['test.js'] = `import { defineTest } from '#harness';

// Generated by tools/lean-packages/${KEY}.js
export default defineTest({
	spec: [${c.spec.map((s) => `'renderer.${s}'`).join(', ')}],
	description: ${js(c.description)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true }${api4 ? ', compatibility: { componentApi: 4 }' : ''}${ce ? ', customElement: true' : ''} },
	test({ module, ...t }) {
		return module.test(t, [
${runs.join(',\n')}
		]);
	}
});
`;
	return out;
}

/* ------------------------------------------------------------------ cases */

/** @type {Case[]} */
const cases = [];
const add = (name, spec, description, root, runs, rest = {}) => {
	if (cases.some((c) => c.name === name)) throw new Error('two cases ' + name);
	cases.push({ name, spec, description, root, runs, ...rest });
};

/** Every kind of statement, and a child of the renderer `inner` that is created later. */
const full = (r, inner) => [
	'Root', r, ['a', 'b'],
	[
		['state', 'n', cat(v('a'), '0')],
		['log', cat('init ', v('a'), v('b'))],
		['effect', cat('n ', v('n'))],
		['effect', cat('b ', v('b'))],
		['exVal', 'kind', cat('kind ', v('a'))],
		['exSet', 'more', 'n', cat(v('n'), '+')],
		['exGet', 'current', cat(v('n'), v('b'))],
		['exFire', 'ping', 'ping', v('n')]
	],
	[
		'x', text(v('a')),
		el('p', text(v('n')), when(v('b'), comp('Later', inner, [['state', 'm', v('q')], ['log', cat('later ', v('q'))], ['effect', cat('q ', v('q'))]], { q: cat(v('b'), v('n')) }, el('i', text(v('q')), text(v('m')))))),
		comp('Child', inner, [['effect', cat('child ', v('q'))]], { q: v('n') }, el('c', text(v('q'))))
	]
];
const life = [
	['read', 'kind'], ['read', 'more'], ['flush'], ['call', 'more'], ['call', 'current'], ['flush'], ['set', { b: 'B', other: 'O' }], ['flush'], ['on', 'l1', 'ping'], ['on', 'l2', 'ping'], ['call', 'ping'],
	['off', 'l1'], ['call', 'ping'], ['call', 'more'], ['set', { a: 'A', b: '' }], ['flush'], ['call', 'current'], ['destroy'], ['call', 'more'], ['call', 'current'], ['flush']
];

for (const [r, inner] of [['dom', 'dom'], ['a', 'a'], ['a', 'dom'], ['dom', 'z']]) {
	const props = { a: '1' };
	add(
		`life-${r}-${inner}`,
		['mount.props-exports', 'mount.identity', ...(r === 'dom' ? ['cross.mount-dom-component'] : ['cross.mount-dom-target', 'mount.class-component'])],
		`props, exports, component events and reactivity of a component of ${r} with components of ${inner}, mounted with every renderer and in the DOM: only the crossings differ`,
		full(r, inner),
		[
			{ what: 'in the DOM', entry: 'mount', props, anchor: true, ops: life },
			{ what: 'with the renderer a', entry: 'mount', renderer: 'a', target: 'a', props, ops: life },
			{ what: 'with the renderer z', entry: 'mount', renderer: 'z', target: 'z', props, anchor: true, ops: life },
			{ what: 'with a copy of the renderer a', entry: 'mount', renderer: 'wrapper', target: 'a', props, ops: life },
			{ what: 'createClassComponent', entry: 'create', props, ops: life }
		]
	);
}

for (const inner of ['a', 'dom']) {
	const props = { a: '1' };
	add(
		`new-${inner}`,
		['mount.class-component-new', 'mount.class-component-new-dom-target', 'mount.class-component'],
		`new with componentApi 4: the component with components of ${inner} is mounted with its own renderer, without a crossing, and its members work as in the DOM; for a DOM target or anchor the exception of the renderer is thrown`,
		full('a', inner),
		[
			{ what: 'a target of the renderer', entry: 'new', target: 'a', props, ops: life },
			{ what: 'an anchor of the renderer', entry: 'new', target: 'a', props, anchor: true, ops: life.slice(0, 8) },
			{ what: 'a DOM target', entry: 'new', props },
			// the order of the insertions, and so whether content of another renderer is rendered before the exception, is not specified
			...(inner === 'a' ? [{ what: 'a DOM anchor', entry: 'new', props, anchor: true }] : []),
			{ what: 'createClassComponent', entry: 'create', props, anchor: true, ops: life.slice(0, 8) }
		]
	);
}
add(
	'new-dom-component',
	['mount.class-component-new'],
	'new with componentApi 4 for a DOM component: the members of the instance that a custom renderer component has too',
	full('dom', 'a'),
	[{ what: 'a DOM target', entry: 'new', props: { a: '1' }, ops: life }]
);

{
	// without effects: those created while another component is created are lost in the reference when a constructor flushes
	// (`sec-annex-f-inv-detached`, sveltejs/svelte#18522), which is not about renderers
	const props = { a: '1' };
	const ops = [['flush'], ['destroy']];
	add(
		'new-called-inside',
		['mount.class-component-new', 'mount.class-component-new-dom-target'],
		'new with componentApi 4, called by a component of another renderer: the renderer of the target is used, and that of the caller is current again, also after an exception',
		['Root', 'a', ['a'], [['log', v('a')]], ['x', el('p', text(v('a'))), comp('Child', 'a', [], { b: v('a') }, text(v('b')))]],
		[
			{ what: 'by a component of z', entry: 'new', target: 'a', props, outer: ['z', []], ops },
			{ what: 'by a component of a', entry: 'new', target: 'a', anchor: true, props, outer: ['a', []], ops },
			{ what: 'by a DOM component', entry: 'new', target: 'a', props, outer: ['dom', []], ops },
			{ what: 'by a component of z, with a DOM target', entry: 'new', props, outer: ['z', []] },
			{ what: 'by a component of z, with a DOM anchor', entry: 'new', anchor: true, props, outer: ['z', []] },
			{ what: 'by a component of a, with a DOM target', entry: 'new', props, outer: ['a', []] }
		]
	);
}
{
	const root = (r) => ['Root', r, ['a'], [], [el('p', text(v('a')))]];
	const ops = [['set', { a: '2' }], ['flush'], ['destroy']];
	const props = { a: '1' };
	const at = (renderer) => ({ what: 'with the renderer ' + renderer, entry: 'mount', renderer, target: renderer === 'wrapper' ? 'a' : renderer, props, ops });
	const dom = { what: 'in the DOM', entry: 'mount', props, ops };
	const create = { what: 'createClassComponent', entry: 'create', props, ops };
	add('connect-dom', ['mount.identity', 'cross.mount-dom-component'], 'a DOM component mounted with a renderer crosses through the host method of the renderer, else rendering throws', root('dom'), [dom, at('a'), at('host'), at('embed'), at('bare')]);
	add('connect-embed', ['mount.identity', 'cross.mount-dom-target', 'mount.class-component'], 'a component whose renderer has embed only', root('embed'), [dom, create, at('embed'), at('bare'), at('host')]);
	add('connect-host', ['mount.identity', 'cross.mount-dom-target', 'mount.class-component'], 'a component whose renderer has host only cannot be rendered in the DOM or with a renderer without host', root('host'), [dom, create, at('host'), at('a'), at('bare')]);
	add('connect-throws', ['mount.identity', 'cross.mount-dom-target', 'cross.mount-dom-component', 'mount.class-component'], 'an exception of embed or host is thrown by the entry point', root('a'), [
		{ ...dom, answers: [{ error: 'no' }] },
		{ ...create, answers: [{ error: 'no' }] },
		{ ...at('z'), answers: [{ error: 'no' }] },
		{ ...at('z'), answers: [{ node: ['el', 'other'] }] }
	]);
	add('script-throws', ['mount.identity', 'mount.class-component', 'cross.mount-dom-target'], 'an exception of a script is thrown by the entry point, which leaves the target as it was', ['Root', 'a', ['a'], [['log', v('a')]], ['x', comp('Child', 'dom', [['log', 'child'], ['fail', 'script']], {}, 'y')]], [
		dom, create, at('a'), at('z')
	]);
}

/* contexts */
{
	const reads = (...keys) => keys.map((k) => ['get', k, k]);
	const show = (...keys) => el('ctx', text(cat(...keys.flatMap((k) => [v(k), '/']))));
	const root = (r, x, y) => [
		'Root', r, ['on'],
		[...reads('m', 'n'), ['log', cat('root ', v('m'), v('n'))], ['set', 'n', cat('root:', v('n'))], ['get', 'again', 'n'], ['log', v('again')], ['set', 'r', 'R']],
		[
			show('m', 'n'),
			comp('One', x, [['set', 'one', '1'], ['set', 'm', 'one:m']], {}, el('one', comp('Two', y, [...reads('m', 'n', 'one', 'r')], {}, show('m', 'n', 'one', 'r')))),
			when(v('on'), comp('Later', y, [...reads('m', 'n', 'one'), ['set', 'later', 'L']], {}, comp('Last', x, reads('m', 'n', 'r', 'later'), {}, show('m', 'n', 'r', 'later'))))
		]
	];
	const ops = [['set', { on: '1' }], ['flush'], ['set', { on: '' }], ['flush'], ['set', { on: '2' }], ['flush'], ['destroy']];
	const context = [['m', 'given'], ['n', 'N']];
	const around = [['m', 'outer'], ['k', 'K']];
	for (const [r, x, y] of [['dom', 'dom', 'dom'], ['a', 'a', 'a'], ['a', 'dom', 'z'], ['dom', 'a', 'dom']]) {
		const custom = r === 'dom' ? 'z' : 'a';
		add(
			`context-${r}-${x}-${y}`,
			['mount.context', 'cross.context'],
			`getContext in components of ${r}, ${x} and ${y} reads the nearest entry of an ancestor, else the context option, which is not modified`,
			root(r, x, y),
			[
				{ what: 'in the DOM', entry: 'mount', context, ops },
				{ what: 'without the option', entry: 'mount', ops },
				{ what: 'with a renderer', entry: 'mount', renderer: custom, target: custom, context, ops },
				{ what: 'createClassComponent', entry: 'create', context, ops },
				{ what: 'called by a component, with the option', entry: 'mount', renderer: custom, target: custom, context: [['n', 'N']], outer: ['dom', around], ops },
				{ what: 'called by a component, without the option', entry: 'mount', renderer: custom, target: custom, outer: ['z', around], ops },
				// A `mount` without the renderer option that a component of a custom renderer calls is left out: the reference uses the
				// renderer that is current instead of the DOM.
				{ what: 'called by a component, in the DOM', entry: 'mount', context, outer: ['dom', around], ops }
			]
		);
	}
}

/* contexts through snippets */
{
	const reads = (...keys) => keys.map((k) => ['get', k, k]);
	const show = (...keys) => el('ctx', text(cat(...keys.flatMap((k) => [v(k), '/']))));
	// components of `x` render snippets of the root component, of `r`, with components of `r`, `x` and `y` in them
	const root = (r, x, y) => [
		'Root', r, ['on'],
		[...reads('m'), ['set', 'r', cat('R', v('m'))]],
		[
			comp('Box', x, [...reads('m', 'r'), ['set', 'box', cat('B', v('r'))], ['set', 'm', cat('box:', v('m'))]], { on: v('on') },
				el('box',
					snip('children', r, { p: v('on') },
						el('s', text(v('p'))),
						comp('Leaf', r, reads('m', 'r', 'box'), {}, show('m', 'r', 'box')),
						comp('Inner', x, [['set', 'inner', 'I']], { q: v('p') },
							snip('row', r, { p: v('q') }, comp('Deep', y, reads('m', 'box', 'inner'), {}, show('m', 'box', 'inner')), text(v('p')))
						),
						when(v('p'), comp('Late', x, reads('m', 'r', 'box', 'inner'), {}, show('m', 'r', 'box', 'inner')))
					),
					show('m', 'r')
				)
			)
		]
	];
	const ops = [['set', { on: '1' }], ['flush'], ['set', { on: '' }], ['flush'], ['set', { on: '2' }], ['flush'], ['destroy']];
	const context = [['m', 'given'], ['n', 'N']];
	for (const [r, x, y] of [['dom', 'dom', 'dom'], ['a', 'a', 'a'], ['dom', 'a', 'dom'], ['a', 'dom', 'a'], ['dom', 'a', 'z'], ['a', 'z', 'dom']]) {
		const custom = r === 'dom' ? 'z' : 'a';
		add(
			`snippet-context-${r}-${x}-${y}`,
			['mount.context', 'cross.context'],
			`components of ${r}, ${x} and ${y} in snippets of ${r} that components of ${x} render read the entries of the components that render them, across the crossings of the snippets`,
			root(r, x, y),
			[
				{ what: 'in the DOM', entry: 'mount', context, ops },
				{ what: 'with a renderer', entry: 'mount', renderer: custom, target: custom, context, anchor: true, ops },
				{ what: 'createClassComponent', entry: 'create', props: { on: '1' }, context, ops: ops.slice(2) }
			]
		);
	}
}

/* custom elements */
for (const [shadow, inner] of [[true, 'a'], [true, 'dom'], [false, 'dom'], [false, 'z']]) {
	const entry = shadow ? 'ce' : 'ce-none';
	const [, , ps, script, body] = full('a', inner);
	const plainScript = script.filter(([k]) => !k.startsWith('ex'));
	const flush = [['set', { b: 'B' }], ['flush'], ['set', { a: 'A', b: '' }], ['flush'], ['destroy']];
	add(
		`element-${shadow ? 'shadow' : 'light'}-${inner}`,
		['ce.crossing'],
		`a custom element of a custom renderer component with components of ${inner} renders it across a crossing in the DOM, ${shadow ? 'in the shadow root' : 'in the element after its children'}`,
		['Root', 'a', ps, plainScript, body],
		[{ what: 'connected', entry, props: { a: '1' }, ops: [['flush'], ...flush] }],
		{ shadow }
	);
}

/* ------------------------------------------------------------------ output */

const inputs = cases.flatMap((c) => c.runs.map((r) => input(c, r)));
const outputs = model(inputs);
/** @type {Map<string, string>} */
const wanted = new Map();
let at = 0;
for (const c of cases) {
	const outs = outputs.slice(at, (at += c.runs.length));
	for (const [file, content] of Object.entries(files(c, outs))) wanted.set(path.join(c.name, file), content);
}

/** @type {string[]} */
const existing = [];
(function walk(dir, prefix) {
	if (!fs.existsSync(dir)) return;
	for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
		if (e.isDirectory()) walk(path.join(dir, e.name), path.join(prefix, e.name));
		else existing.push(path.join(prefix, e.name));
	}
})(OUT, '');

const problems = [];
for (const f of existing) if (!wanted.has(f)) problems.push(`extra: ${f}`);
for (const [f, content] of wanted) {
	const p = path.join(OUT, f);
	if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
	else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${f}`);
}
if (check) {
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
} else {
	for (const f of existing) if (!wanted.has(f)) fs.rmSync(path.join(OUT, f));
	for (const [f, content] of wanted) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		if (!fs.existsSync(p) || fs.readFileSync(p, 'utf8') !== content) fs.writeFileSync(p, content);
	}
	if (fs.existsSync(OUT)) for (const d of fs.readdirSync(OUT)) if (!cases.some((c) => c.name === d)) fs.rmSync(path.join(OUT, d), { recursive: true });
}
console.log(`${cases.length} tests, ${inputs.length} runs`);
