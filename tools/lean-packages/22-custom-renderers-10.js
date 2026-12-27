#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-22-custom-renderers-10 from the Lean
 * model of formal/lean/SvelteElements/Pkg22CustomRenderers10*.lean (Annex D.12): bindings of components, actions, attachments,
 * legacy components, slots, effects and `await` expressions with renderers.
 *
 *   node tools/lean-packages/22-custom-renderers-10.js [--check] [--model <svelte-model>]
 *
 * A test has one program or more, in most tests the same program with other renderers (the first one in the DOM). A program is mounted, and then
 * exported functions are called, with flushes, and it is unmounted. After the mount and after every operation the test compares with
 * the model:
 *
 * - the console: what scripts, effects, reactive statements, lifecycle functions, actions and attachments logged, and results of functions;
 * - the calls of `embed` and `host`, with the host and the guest;
 * - the tree of the target: the renderer of every node, the attributes, and the actions and attachments that were called with it.
 *
 * The same construct has several forms in the source that are one in the model: `<svelte:component>` for an if block with a component, attach tags on a
 * component element that spreads them, and an `await` expression in the root, in the template or in the script of another component.
 *
 * Programs with `await` update their state and settle promises instead; after every step the tree and the pending calls are compared.
 *
 * Every operation of a renderer throws when it gets a node of another renderer.
 *
 * Left out, because the reference implementation does not follow the specification there (tests/suite/22-custom-renderers has expected
 * failures for it): content of named slots and of slots with `let:` that belongs to another renderer than the component around the `<slot>` element.
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '22-custom-renderers-10';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const args = process.argv.slice(2);
const option = (name, value) => (args.includes(name) ? args[args.indexOf(name) + 1] : value);
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-' + KEY);
const check = args.includes('--check');
const BIN = option('--model', process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));

/** @param {any[]} inputs */
function model(inputs) {
	const res = spawnSync(BIN, ['elements-pkg-' + KEY], { cwd: ROOT, input: JSON.stringify(inputs), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.error ?? ''} ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	const out = JSON.parse(res.stdout);
	inputs.forEach((x, i) => {
		if (!Array.isArray(out[i])) throw new Error(`model: ${JSON.stringify(out[i])} for ${JSON.stringify(x).slice(0, 900)}`);
	});
	return out;
}

/** The renderers: `[id, embed, host]`. */
const RENDERERS = { dom: null, a: [0, true, true], z: [1, true, true], embed: [2, true, false], host: [3, false, true] };

const RECORD = `import { mount, unmount } from 'svelte';
import { createRenderer } from 'svelte/renderer';

/** The console and the calls of \`embed\` and \`host\` since the last check, all crossings, and for the nodes the functions that got them. */
let out = [];
let opened = [];
let crossings = [];
let called = new Map();
let promises = [];

const show = (value) => (typeof value === 'object' && value !== null ? 'object' : String(value));
export const log = (...values) => void out.push(values.map(show).join(' '));

function call(name, node, value) {
	log(name, 'on', isDom(node) ? node.localName : node.name, value);
	called.set(node, [...(called.get(node) ?? []), name].sort());
}
/** An action that logs. */
export const action = (name) => (node, value) => {
	call(name, node, value);
	return { update: (value) => log(name, 'update', value), destroy: () => log(name, 'destroy') };
};
/** An attachment that logs. */
export const attachment = (name, value) => (node) => {
	call(name, node, value);
	return () => log(name, 'off', value);
};
/** The promise of a call number \`j\` with an argument, which the test settles. */
export const ask = (j, request) => new Promise((resolve) => promises.push({ key: j + ':' + request, resolve }));

const isDom = (node) => node instanceof Node;
const childrenOf = (node) => [...(isDom(node) ? node.childNodes : node.children)];
const idOf = (renderer) => (renderer === null ? 'dom' : renderer.id);

/** Creates a node of a kind with a renderer (null for the DOM). */
function create(renderer, [type, data]) {
	if (type === 'el') return renderer ? renderer.createElement(data) : document.createElement(data);
	if (type === 'text') return renderer ? renderer.createText(data) : document.createTextNode(data);
	return renderer ? renderer.createFragment() : document.createDocumentFragment();
}
const append = (renderer, parent, node) => (renderer ? renderer.insert(parent, node, null) : parent.append(node));

/** Answers a call of \`embed\` or \`host\`. */
function connect(kind, host, guest) {
	const crossing = { guest, node: create(host, ['el', 'link']), container: create(guest, ['fragment']) };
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

/** The children of a node without markers: texts, elements with their renderer, attributes and actions, and crossings. */
function view(parent) {
	const result = [];
	for (const node of childrenOf(parent)) {
		const crossing = crossings.find((crossing) => crossing.node === node);
		const type = isDom(node) ? { 1: 'element', 3: 'text' }[node.nodeType] : node.type;
		if (crossing) result.push({ cross: idOf(crossing.guest), in: isDom(node) ? 'dom' : node.id, kids: view(crossing.container) });
		else if (type === 'element') {
			const atts = isDom(node) ? Object.fromEntries([...node.attributes].map((a) => [a.name, a.value])) : node.attributes;
			result.push({
				el: isDom(node) ? node.localName : node.name,
				r: isDom(node) ? 'dom' : node.id,
				...(Object.keys(atts).length && { atts: { ...atts } }),
				...(called.has(node) && { called: called.get(node) }),
				kids: view(node)
			});
		} else if (type === 'text' && node.data !== '') {
			if (typeof result.at(-1) === 'string') result.push(result.pop() + node.data);
			else result.push(node.data);
		}
	}
	return result;
}

function start(renderer, anchor) {
	out = [];
	opened = [];
	crossings = [];
	called = new Map();
	promises = [];
	const target = create(renderer, renderer ? ['fragment'] : ['el', 'main']);
	append(renderer, target, create(renderer, ['text', 'old']));
	const after = anchor && create(renderer, ['text', 'after']);
	if (after) append(renderer, target, after);
	return { target, ...(after && { anchor: after }), ...(renderer && { renderer }) };
}

/** Runs a program: mounts it, and does the operations. */
export function run({ assert, flushSync }, Component, renderer, { what, anchor, ops }, steps) {
	const options = start(renderer, anchor);
	const app = mount(Component, options);
	const compare = (step, name) => {
		assert.deepEqual(out, step.out, what + ', ' + name + ': the console');
		assert.deepEqual(opened, step.opened, what + ', ' + name + ': the calls of embed and host');
		assert.deepEqual(view(options.target), step.tree, what + ', ' + name + ': the content of the target');
		out = [];
		opened = [];
	};
	compare(steps[0], 'mount');
	for (const [i, [kind, name]] of ops.entries()) {
		if (kind === 'call') log(name, 'gives', app[name]());
		else if (kind === 'flush') flushSync();
		else unmount(app);
		compare(steps[i + 1], i + 1 + ' ' + kind + ' ' + (name ?? ''));
	}
}

/** Runs a program with \`await\` expressions. */
export async function runAsync({ assert, tick }, Component, renderer, { what, anchor }, steps) {
	const options = start(renderer, anchor);
	let set;
	const app = mount(Component, { ...options, props: { given: (fn) => (set = fn) } });
	for (const [i, { action, pending, opened: calls, tree }] of steps.entries()) {
		if (action?.update) set(action.update);
		if (action?.resolve) {
			for (const p of promises.filter((p) => p.key === action.resolve[0])) {
				promises.splice(promises.indexOf(p), 1);
				p.resolve(action.resolve[1]);
			}
		}
		await tick();
		await tick();
		const name = what + ', step ' + i + ' ' + JSON.stringify(action);
		assert.deepEqual(view(options.target), tree, name + ': the content of the target');
		for (const key of pending) assert.ok(promises.some((p) => p.key === key), name + ': the promise ' + key);
		if (!calls) continue;
		assert.deepEqual(opened.map(String).sort(), calls, name + ': the calls of embed and host');
		opened = [];
	}
	await unmount(app);
	assert.deepEqual(view(options.target), [anchor ? 'oldafter' : 'old'], what + ': the content of the target after the unmount');
}
`;

const js = (x) => JSON.stringify(x);

/* ------------------------------------------------------------------ programs */

const v = (x) => ['var', x];
const cat = (...xs) => xs.reduceRight((b, a) => ['cat', a, b]);
const has = (e) => ['has', e];
const text = (e) => ['text', e];
/** An element: its name, its attributes, its actions (`use`) and attachments (`attach`), and its children. */
const el = (name, ats = {}, ...kids) => {
	const { use = {}, attach = {}, ...rest } = ats;
	return ['el', name, Object.entries(rest), [...Object.entries(use).map((u) => ['use', ...u]), ...Object.entries(attach).map((u) => ['attach', ...u])], kids];
};
const when = (e, ...kids) => ['if', e, kids];
/** The same for one component, as a `<svelte:component>` whose component is null when the condition is falsy. */
const dynamic = (e, component) => ['if', e, [component], 'dynamic'];
/** An element whose attachments come from the component element. */
const rest = (element) => [...element, 'rest'];
/** A function binding `() => get, (v) => (y = set)`. */
const fn = (get, y, set) => ['fn', get, y, set];
const slot = (name = 'default', ats = {}, ...kids) => ['slot', name, Object.entries(ats), kids];
/** Content for a slot, with `let:` directives `{ prop: name }`: that of the default slot, or a `svelte:fragment`, or for a string `name` that ends
 * with `*` one element with the `slot` attribute. */
const fill = (name, lets, ...kids) => ['fill', name, Object.entries(lets), kids];
/**
 * A component element. `ats` are attributes, `bind` component bindings `{ prop: variable }` or function bindings `{ prop: fn(get, variable, set) }`,
 * `self` the variable of `bind:this` or `fn(...)`, `content` what is between its tags. The attachments of an element of the component's template that is
 * in `rest(...)` are given by attach tags on the component element, and reach the element by a spread attribute.
 * @param {string} name @param {string} r
 * @param {{ legacy?: boolean, props?: Record<string, string>, script?: any[], ats?: Record<string, any>, bind?: Record<string, any>, self?: any, content?: any[] }} options
 */
const comp = (name, r, options, ...body) => ['comp', name, r, options, body];
const kid = (t) => (typeof t === 'string' ? text(t) : t);

const bound = (y) => (typeof y === 'string' ? ['bind', y] : y);

/** The template as the model reads it. */
const plain = (t) => {
	t = kid(t);
	if (t[0] === 'el') return ['el', t[1], t[2], t[3], t[4].map(plain)];
	if (t[0] === 'if') return ['if', t[1], t[2].map(plain)];
	if (t[0] === 'slot') return ['slot', t[1], t[2], t[3].map(plain)];
	if (t[0] === 'fill') return ['fill', t[1].replace('*', ''), t[2], t[3].map(plain)];
	if (t[0] === 'comp') {
		const { props = {}, script = [], ats = {}, bind = {}, self = null, content = [] } = t[3];
		return [
			'comp', RENDERERS[t[2]], Object.entries(props), script,
			[...Object.entries(ats), ...Object.entries(bind).map(([x, y]) => [x, bound(y)])],
			self && bound(self), content.map(plain), t[4].map(plain)
		];
	}
	return t;
};

/** The files of the components of a program. All of its names get the suffix `tag`. */
function sources(root, tag) {
	/** @type {Record<string, string>} */
	const files = {};
	/** Returns the attachments that the component element has to give, with their arguments. */
	const component = ([, name, r, options, body]) => {
		const passed = [];
		const { legacy = false, props = {}, script = [] } = options;
		const svelte = new Set();
		const record = new Set();
		const imports = new Set();
		const actions = new Set();
		const uses = (set, x) => (set.add(x), x);
		const ex = (e) => {
			if (typeof e === 'string') return `'${e}'`;
			if (e[0] === 'var') return e[1];
			if (e[0] === 'has') return `(${ex(e[1])} ? 'y' : 'n')`;
			return `((${ex(e[1])} ?? '') + (${ex(e[2])} ?? ''))`;
		};
		const logs = (s, e) => `{\n\t\tconst value = ${ex(e)};\n\t\t${uses(record, 'log')}('${s}', value);\n\t\treturn () => log('${s} off', value);\n\t}`;
		const lines = script.map(([k, a, b, c]) => {
			switch (k) {
				case 'state':
					return legacy ? `let ${a} = ${ex(b)};` : `let ${a} = $state(${ex(b)});`;
				case 'log':
					return `${uses(record, 'log')}('${a}', ${ex(b)});`;
				case 'user':
					return `$effect(() => ${logs(a, b)});`;
				case 'pre':
					return `$effect.pre(() => ${logs(a, b)});`;
				case 'mount':
					return `${uses(svelte, 'onMount')}(() => {\n\t\t${uses(record, 'log')}('${a} mount');\n\t\treturn () => log('${a} unmount');\n\t});`;
				case 'gone':
					return `${uses(svelte, 'onDestroy')}(() => ${uses(record, 'log')}('${a} gone'));`;
				case 'exSet':
					return `export function ${a}() {\n\t\t${b} = ${ex(c)};\n\t}`;
				case 'exGet':
					return `export function ${a}() {\n\t\treturn ${ex(b)};\n\t}`;
				case 'exCall':
					return `export function ${a}() {\n\t\treturn ${b}?.${c}();\n\t}`;
				case 're':
					return `$: ${uses(record, 'log')}('${a}', ${ex(b)});`;
				case 'assign':
					return `$: ${a} = ${ex(b)};`;
			}
			throw new Error(k);
		});
		const attribute = ([x, e]) => (typeof e === 'string' ? ` ${x}="${e}"` : ` ${x}={${ex(e)}}`);
		const binding = (y) => (typeof y === 'string' ? y : `() => ${ex(y[1])}, (v) => (${y[2]} = ${ex(y[3])})`);
		const lets = (l) => l.map(([p, x]) => (p === x ? ` let:${p}` : ` let:${p}={${x}}`)).join('');
		const nodes = (kids, more = '') => kids.map((t) => node(kid(t), more)).join('');
		const node = (t, more = '') => {
			switch (t[0]) {
				case 'text':
					return typeof t[1] === 'string' ? t[1] : `{${ex(t[1])}}`;
				case 'el': {
					const directives = t[3].map(([k, s, e]) => {
							if (k === 'attach' && t[5] === 'rest') {
								passed.push([s, e]);
								return '';
							}
						if (k === 'attach') return ` {@attach ${uses(record, 'attachment')}('${s}', ${ex(e)})}`;
						uses(record, 'action');
						return ` use:${uses(actions, s)}={${ex(e)}}`;
					});
					return `<${t[1]}${more}${t[2].map(attribute).join('')}${directives.join('')}${t[5] === 'rest' ? ' {...rest}' : ''}>${nodes(t[4])}</${t[1]}>`;
				}
				case 'if':
					if (t[3] === 'dynamic') return node(t[2][0]).replace(/^<(\w+)([^]*?)(<\/\1>)?$/, (_, c, more, end) => `<svelte:component this={${ex(t[1])} ? ${c} : null}${more}${end ? '</svelte:component>' : ''}`);
					return `{#if ${ex(t[1])}}${nodes(t[2])}{/if}`;
				case 'slot':
					return `<slot${t[1] === 'default' ? '' : ` name="${t[1]}"`}${t[2].map(attribute).join('')}>${nodes(t[3])}</slot>`;
				case 'comp': {
					const file = t[1] + tag;
					imports.add(`import ${file} from './${file}.svelte';`);
					const given = component(t);
					const { ats = {}, bind = {}, self, content = [] } = t[3];
					const all = [...Object.entries(ats).map(attribute), ...Object.entries(bind).map(([p, x]) => ` bind:${p}={${binding(x)}}`), ...(self ? [` bind:this={${binding(self)}}`] : [])];
					for (const [s, e] of given) all.push(` {@attach ${uses(record, 'attachment')}('${s}', ${ex(e[0] === 'var' && ats[e[1]] ? ats[e[1]] : e)})}`);
					let inner = '';
					for (const [, s, l, kids] of content) {
						if (s === 'default') {
							if (l.length) all.push(lets(l));
							inner += nodes(kids);
						} else if (s.endsWith('*')) inner += nodes(kids, lets(l));
						else inner += `<svelte:fragment slot="${s}"${lets(l)}>${nodes(kids)}</svelte:fragment>`;
					}
					return `<${file}${all.join('')}${inner ? `>${inner}</${file}>` : ' />'}`;
				}
			}
			throw new Error(t[0]);
		};
		const template = nodes(body);
		const given = Object.entries(props);
		const all = [
			...(svelte.size ? [`import { ${[...svelte].sort().join(', ')} } from 'svelte';`] : []),
			...(record.size ? [`import { ${[...record].sort().join(', ')} } from './record.js';`] : []),
			...[...imports].sort(),
			...(legacy ? given.map(([x, d]) => `export let ${x} = '${d}';`) : given.length ? [`let { ${given.map(([x, d]) => `${x} = $bindable('${d}')`).join(', ')}${passed.length ? ', ...rest' : ''} } = $props();`] : []),
			...[...actions].sort().map((s) => `const ${s} = action('${s}');`),
			...lines
		];
		const file = `${name}${tag}.svelte`;
		if (files[file] !== undefined) throw new Error('two components ' + file);
		files[file] = `<svelte:options runes={${!legacy}}${r === 'dom' ? '' : ` customRenderer="./${r}.js"`} />\n${all.length ? `<script>\n${all.map((l) => `\t${l}\n`).join('')}</script>\n` : ''}${template}\n`;
		return passed;
	};
	component(root);
	return files;
}

/**
 * @typedef {{ what: string, root: any[], mount?: string, anchor?: boolean, ops: any[][] }} Program
 * @typedef {{ name: string, spec: string[], description: string, programs?: Program[], async?: any }} Case
 */

const call = (...names) => names.flatMap((name) => [['call', name], ['flush']]);

/** The tree of the model as the record shows it: adjacent texts are one. */
const tree = (kids) => {
	const out = [];
	for (const k of kids) {
		if (typeof k === 'string') {
			if (typeof out.at(-1) === 'string') out.push(out.pop() + k);
			else out.push(k);
		} else out.push({ ...k, ...(k.called && { called: k.called.slice().sort() }), kids: tree(k.kids) });
	}
	return out;
};

const rendererFile = (r) => `import { make } from './record.js';\nexport default make(${RENDERERS[r].join(', ')});\n`;

/* ------------------------------------------------------------------ programs with await */

/** The expression of the command `async` in JavaScript. */
const num = (e) => {
	if ('src' in e) return 's' + e.src;
	if ('der' in e) return 'd' + e.der;
	if ('lit' in e) return String(e.lit);
	if ('add' in e) return `(${num(e.add[0])} + ${num(e.add[1])})`;
	return `(${e.ite.map(num).join(' ? ').replace(/ \? (?=[^?]*$)/, ' : ')})`;
};

/** The template of an `await` program with renderers instead of names: `['comp', name, r, kids]`. */
const plainA = (t) => {
	if (typeof t === 'string') return t;
	if (t[0] === 'comp') return ['comp', RENDERERS[t[2]], t[3].map(plainA)];
	if (t[0] === 'el' || t[0] === 'if') return [t[0], t[1], t[2].map(plainA)];
	return t;
};

/**
 * The files of a program with `await` expressions. A component gets the values that it shows as props; but `['comp', name, r, kids, 'own']` gets the sources
 * and has the `await` expressions of its content in its own template, and with 'script' in its own script. The machine makes no difference between
 * them, since the content waits for all of them.
 */
function asyncSources({ root: [name, r, body], program }, tag) {
	/** @type {Record<string, string>} */
	const files = {};
	const values = (kids) => kids.flatMap((t) => (typeof t === 'string' ? [] : t[0] === 'val' ? [t[1]] : t[0] === 'if' ? [t[1], ...values(t[2])] : values(t[0] === 'comp' ? t[3] : t.at(-1))));
	const value = program.nodes.map((n) => ('src' in n ? 's' + n.src : 'der' in n ? 'd' + n.der : `await ask(${n.async}, ${num(program.asyncs[n.async])})`));
	const component = (name, r, body, main, mode) => {
		const imports = [];
		const expression = (i) => (main || mode === 'own' ? value[i] : mode === 'script' && 'async' in program.nodes[i] ? 'a' + program.nodes[i].async : mode ? value[i] : 'v' + i);
		const shared = [...program.sources.map((_, i) => 's' + i), ...program.deriveds.map((_, i) => 'd' + i)];
		const nodes = (kids) => kids.map((t) => {
			if (typeof t === 'string') return t;
			if (t[0] === 'val') return `{${expression(t[1])}}`;
			if (t[0] === 'el') return `<${t[1]}>${nodes(t[2])}</${t[1]}>`;
			if (t[0] === 'if') return `{#if ${expression(t[1])}}${nodes(t[2])}{/if}`;
			const file = t[1] + tag;
			imports.push(`import ${file} from './${file}.svelte';`);
			component(t[1], t[2], t[3], false, t[4]);
			if (t[4]) return `<${file}${shared.map((x) => ` ${x}={${x}}`).join('')} />`;
			return `<${file}${[...new Set(values(t[3]))].map((i) => ` v${i}={${expression(i)}}`).join('')} />`;
		}).join('');
		const template = nodes(body);
		const lines = main
			? [
				...(value.some((x, i) => x.startsWith('await') && values(body.filter((t) => !t[4])).includes(i)) ? ["import { ask } from './record.js';"] : []),
				...imports,
				'let { given } = $props();',
				...program.sources.map((x, i) => `let s${i} = $state(${x});`),
				...program.deriveds.map((e, i) => `let d${i} = $derived(${num(e)});`),
				`given((writes) => {\n\t\tfor (const [i, value] of writes) {\n${program.sources.map((_, i) => `\t\t\tif (i === ${i}) s${i} = value;\n`).join('')}\t\t}\n\t});`
			]
			: mode
			? [
				"import { ask } from './record.js';", ...imports, `let { ${shared.join(', ')} } = $props();`,
				...(mode === 'script' ? program.nodes.flatMap((n, i) => ('async' in n && values(body).includes(i) ? [`const a${n.async} = $derived(${value[i]});`] : [])) : [])
			]
			: [...imports, ...(values(body).length ? [`let { ${[...new Set(values(body))].map((i) => 'v' + i).join(', ')} } = $props();`] : [])];
		files[`${name}${tag}.svelte`] = `<svelte:options runes={true}${r === 'dom' ? '' : ` customRenderer="./${r}.js"`} />\n<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n${template}\n`;
	};
	component(name, r, body, true);
	return files;
}

/** The model's input for a program. */
const input = (p) => p.program
	? { async: p.program, template: [['comp', p.root[0], p.root[1], p.root[2]]].map(plainA), mount: RENDERERS[p.mount ?? 'dom'], anchor: !!p.anchor }
	: { program: plain(p.root), mount: RENDERERS[p.mount ?? 'dom'], anchor: !!p.anchor, ops: p.ops };

/** The steps that a test compares. */
function steps(p, out) {
	if (!p.program) return out.map((s) => ({ out: s.out, opened: s.opened, tree: tree(s.tree) }));
	return out.map((s, i) => {
		const x = p.program.inputs[i - 1];
		if (x?.pick !== undefined && !s.resolved) throw new Error(`${p.what}: input ${i} settles nothing`);
		const action = !x ? null : x.update ? { update: x.update } : { resolve: [`${s.resolved[0]}:${s.resolved[1]}`, s.resolved[2]] };
		return { action, pending: [...new Set(s.async.runs.map(([j, r]) => `${j}:${r}`))].sort(), ...((p.program.on ? !s.async.runs.length : js(s.tree) !== js(out[0].tree)) && { opened: s.opened.map(String).sort() }), tree: tree(s.tree) };
	});
}

/** The files of a test. @param {Case} c @param {any[]} outs */
function files(c, outs) {
	/** @type {Record<string, string>} */
	const out = { 'record.js': RECORD };
	const used = new Set();
	const isAsync = c.programs.some((p) => p.program);
	const imports = [];
	c.programs.forEach((p, i) => {
		Object.assign(out, p.program ? asyncSources(p, '_' + i) : sources(p.root, '_' + i));
		imports.push(`import Root_${i} from './${p.program ? p.root[0] : p.root[1]}_${i}.svelte';`);
		used.add(p.mount ?? 'dom');
		const walk = (t) => {
			if (!Array.isArray(t)) return;
			if (t[0] === 'comp') used.add(t[2]);
			t.forEach((x) => (Array.isArray(x) ? walk(x) : x && typeof x === 'object' ? walk(x.content) : null));
		};
		if (p.program) used.add(p.root[1]);
		walk(p.root);
	});
	used.delete('dom');
	const names = [...used].sort();
	for (const r of names) out[r + '.js'] = rendererFile(r);
	const run = isAsync ? 'runAsync' : 'run';
	out['main.svelte.js'] = [
		...imports,
		...names.map((r) => `import ${r} from './${r}.js';`),
		`import { ${run} } from './record.js';`,
		'',
		`const programs = [${c.programs.map((p, i) => `[Root_${i}, ${p.mount && p.mount !== 'dom' ? p.mount : 'null'}]`).join(', ')}];`,
		`export ${isAsync ? 'async ' : ''}function test(t, runs) {\n\tfor (const [i, [options, steps]] of runs.entries()) ${isAsync ? 'await ' : ''}${run}(t, ...programs[i], options, steps);\n}\n`
	].join('\n');
	const runs = c.programs.map((p, i) => {
		const options = { what: p.what, ...(p.anchor ? { anchor: true } : {}), ...(p.program ? {} : { ops: p.ops }) };
		return `\t\t\t[\n\t\t\t\t${js(options)},\n\t\t\t\t[\n${steps(p, outs[i]).map((s) => `\t\t\t\t\t${js(s)}`).join(',\n')}\n\t\t\t\t]\n\t\t\t]`;
	});
	out['test.js'] = `import { defineTest } from '#harness';

// Generated by tools/lean-packages/${KEY}.js
export default defineTest({
	spec: [${c.spec.map((s) => `'renderer.${s}'`).join(', ')}],
	description: ${js(c.description)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true${isAsync ? ', async: true' : ''} } },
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
const add = (name, spec, description, programs) => {
	if (cases.some((c) => c.name === name)) throw new Error('two cases ' + name);
	cases.push({ name, spec, description, programs });
};

/** Which renderers the root and the components in it have, and with which one the root is mounted. */
const WORLDS = [
	{ what: 'in the DOM', r: 'dom', x: 'dom' },
	{ what: 'one renderer', r: 'a', x: 'a', mount: 'a' },
	{ what: 'a DOM component in a renderer', r: 'a', x: 'dom', mount: 'a', anchor: true },
	{ what: 'a component of a renderer in the DOM', r: 'dom', x: 'z', anchor: true },
	{ what: 'two renderers, mounted in the DOM', r: 'a', x: 'z' }
];
/** Renderers that have only one of the two methods, so that a crossing uses that of the host or that of the guest. */
const ONE_METHOD = [
	{ what: 'a renderer with embed only in the DOM', r: 'dom', x: 'embed', anchor: true },
	{ what: 'a renderer with host only and a DOM component in it', r: 'host', x: 'dom', mount: 'host' },
	{ what: 'embed only in host only', r: 'host', x: 'embed', mount: 'host' }
];

/** The same program with these renderers: `make(r, x)` is the root component. */
const worlds = (make, ops, list = WORLDS) => list.map(({ r, x, ...rest }) => ({ ...rest, root: make(r, x), ops }));

for (const legacy of [false, true]) {
	add(
		`bindings-${legacy ? 'legacy' : 'runes'}`,
		['construct.bind-component', ...(legacy ? ['construct.legacy'] : [])],
		'bind: of a component prop and bind:this of a component: assignments on both sides, a binding of a binding, the exports object after the flush, and null when the component is destroyed',
		worlds(
			(r, x) => comp('Root', r, {
				legacy,
				script: [
					['state', 'n', '1'], ['state', 'on', 'x'], ['state', 'one', ''], ['state', 'two', ''],
					['exSet', 'set', 'n', cat(v('n'), '+')], ['exGet', 'get', v('n')], ['exSet', 'off', 'on', ''], ['exSet', 'again', 'on', 'x'],
					['exCall', 'inner', 'one', 'bump'], ['exCall', 'inner2', 'two', 'bump'], ['exCall', 'read', 'two', 'value'], ['exGet', 'refs', cat(has(v('one')), has(v('two')))]
				]
			},
			el('p', { title: v('n') }, text(v('n')), has(v('one')) && text(has(v('one'))), text(has(v('two')))),
			comp('One', x, { legacy, props: { m: 'd' }, bind: { m: 'n' }, self: 'one', script: [['exSet', 'bump', 'm', cat(v('m'), '1')], ['exGet', 'value', v('m')], ...(legacy ? [['re', 'one', v('m')]] : [['user', 'one', v('m')]])] },
				el('b', {}, text(v('m'))),
				comp('Deep', r, { legacy, props: { k: 'd', own: 'own' }, bind: { k: 'm' }, script: [['mount', 'deep']] }, el('i', {}, text(v('k')), text(v('own'))))),
			when(v('on'), comp('Two', x, { legacy, props: { m: 'd' }, bind: { m: 'n' }, self: 'two', script: [['exSet', 'bump', 'm', cat(v('m'), '2')], ['exGet', 'value', v('m')], ['gone', 'two']] }, el('u', {}, text(v('m')))))
			),
			[['call', 'refs'], ['flush'], ...call('refs', 'set', 'inner', 'get', 'inner2', 'read', 'off', 'refs', 'inner2', 'inner', 'again', 'refs', 'inner2'), ['destroy'], ['call', 'refs'], ['call', 'get']]
		)
	);
	add(
		`actions-${legacy ? 'legacy' : 'runes'}`,
		['construct.use-attach', ...(legacy ? ['construct.legacy'] : [])],
		'actions and attachments get the element that the renderer created, once it is in the tree; updates and teardowns, also in an if block and in a component of another renderer',
		worlds(
			(r, x) => comp('Root', r, { legacy, script: [['state', 'n', '1'], ['state', 'on', 'x'], ['exSet', 'set', 'n', cat(v('n'), '+')], ['exSet', 'off', 'on', ''], ['exSet', 'again', 'on', 'x'], ['mount', 'root']] },
				el('p', { use: { one: v('n'), two: 'fixed' }, attach: { three: v('n'), four: 'fixed' }, title: v('n') }, el('b', { use: { deep: v('on') } }, 'x')),
				when(v('on'), el('i', { use: { five: v('n') }, attach: { six: v('n') } })),
				comp('Child', x, { legacy, props: { m: 'd' }, ats: { m: v('n') }, script: [['mount', 'child']] }, el('u', { use: { seven: v('m') }, attach: { eight: v('m') } }, text(v('m'))))
			),
			[['flush'], ...call('set', 'off', 'set', 'again', 'set'), ['destroy']],
			[...WORLDS, ...ONE_METHOD]
		)
	);
}

/** Function bindings: reads call the getter, and assignments the setter, in another component and through a second binding. */
for (const legacy of [false, true]) {
	add(
		`bindings-functions-${legacy ? 'legacy' : 'runes'}`,
		['construct.bind-component', ...(legacy ? ['construct.legacy'] : [])],
		'function bindings of a component prop and of bind:this: the getter and the setter compute other values, also through the binding of a component in the component',
		worlds(
			(r, x) => comp('Root', r, {
				legacy,
				script: [
					['state', 'n', '1'], ['state', 'on', 'x'], ['state', 'one', ''], ['state', 'two', ''],
					['exSet', 'set', 'n', cat(v('n'), '+')], ['exGet', 'get', v('n')], ['exSet', 'off', 'on', ''], ['exSet', 'again', 'on', 'x'],
					['exCall', 'inner', 'one', 'bump'], ['exCall', 'deep', 'one', 'deep'], ['exCall', 'inner2', 'two', 'bump'], ['exCall', 'read', 'two', 'value'], ['exGet', 'refs', cat(has(v('one')), has(v('two')))]
				]
			},
			el('p', { title: v('n') }, text(v('n')), text(has(v('one'))), text(has(v('two')))),
			comp('One', x, { legacy, props: { m: 'd' }, bind: { m: fn(cat('<', v('n')), 'n', cat(v('v'), '!')) }, self: fn(v('one'), 'one', v('v')), script: [['state', 'ref', ''], ['exSet', 'bump', 'm', cat(v('m'), '1')], ['exCall', 'deep', 'ref', 'bump'], ...(legacy ? [['re', 'one', v('m')]] : [['user', 'one', v('m')]])] },
				el('b', {}, text(v('m'))),
				comp('Deep', r, { legacy, props: { k: 'd' }, bind: { k: fn(cat(v('m'), '>'), 'm', cat('?', v('v'))) }, self: 'ref', script: [['exSet', 'bump', 'k', cat(v('k'), '2')], ['gone', 'deep']] }, el('i', {}, text(v('k'))))),
			dynamic(v('on'), comp('Two', x, { legacy, props: { m: 'd' }, bind: { m: 'n' }, self: fn(v('two'), 'two', v('v')), script: [['exSet', 'bump', 'm', cat(v('m'), '3')], ['exGet', 'value', v('m')], ['mount', 'two'], ['gone', 'two']] }, el('u', {}, text(v('m')))))
			),
			[['call', 'refs'], ['flush'], ...call('refs', 'set', 'inner', 'get', 'deep', 'get', 'inner2', 'read', 'off', 'refs', 'inner2', 'inner', 'again', 'refs', 'inner2'), ['destroy'], ['call', 'refs'], ['call', 'get']]
		)
	);
}

add(
	'attachments-spread',
	['construct.use-attach'],
	'attach tags on a component element, whose component spreads them onto an element, also when it is of another renderer',
	worlds(
		(r, x) => comp('Root', r, { script: [['state', 'n', '1'], ['state', 'on', 'x'], ['exSet', 'set', 'n', cat(v('n'), '+')], ['exSet', 'off', 'on', ''], ['exSet', 'again', 'on', 'x']] },
			comp('One', x, { props: { m: 'd' }, ats: { m: v('n') }, script: [['mount', 'one']] }, rest(el('p', { attach: { first: 'fixed', second: 'too' }, title: v('m') }, text(v('m'))))),
			when(v('on'), comp('Two', x, { props: { m: 'd' }, ats: { m: v('n') } }, comp('Deep', r, { props: { k: 'd' }, ats: { k: v('m') } }, rest(el('i', { attach: { third: v('k') } })))))
		),
		[['flush'], ...call('set', 'off', 'set', 'again', 'set'), ['destroy']]
	)
);

add(
	'effects-order',
	['construct.effects'],
	'$effect, $effect.pre, onMount, onDestroy and their teardowns in nested and sibling components, on the mount, updates, the change of an if block and the unmount',
	worlds(
		(r, x) => comp('Root', r, { script: [['log', 'root', ''], ['state', 'n', '1'], ['state', 'on', 'x'], ['pre', 'rootpre', v('n')], ['user', 'rootfx', v('n')], ['mount', 'root'], ['gone', 'root'], ['exSet', 'set', 'n', cat(v('n'), '+')], ['exSet', 'off', 'on', ''], ['exSet', 'again', 'on', 'x']] },
			comp('First', x, { props: { m: 'd' }, ats: { m: v('n') }, script: [['gone', 'first'], ['user', 'firstfx', v('m')], ['pre', 'firstpre', v('m')], ['log', 'first', v('m')], ['mount', 'first']] },
				el('p', {}, comp('Inner', r, { props: { k: 'd' }, ats: { k: cat(v('m'), 'i') }, script: [['pre', 'innerpre', v('k')], ['user', 'innerfx', v('k')], ['gone', 'inner']] }, text(v('k'))))),
			when(v('on'), comp('Second', x, { props: { m: 'd' }, ats: { m: v('n') }, script: [['user', 'secondfx', v('m')], ['pre', 'secondpre', v('m')], ['mount', 'second'], ['gone', 'second']] }, text(v('m')))),
			comp('Third', x, { script: [['mount', 'third'], ['gone', 'third']] }, 'end')
		),
		[['flush'], ...call('set', 'off', 'set', 'again', 'set'), ['destroy']]
	)
);

add(
	'legacy-reactive',
	['construct.legacy'],
	'legacy components: export let with and without a given value, state, reactive statements that run in the order of their dependencies, and a slot attribute of an element that is an ordinary attribute',
	worlds(
		(r, x) => comp('Root', r, { legacy: true, script: [['state', 'n', '1'], ['re', 'second', v('double')], ['state', 'double', ''], ['re', 'third', v('more')], ['assign', 'more', cat(v('double'), '!')], ['state', 'more', ''], ['assign', 'double', cat(v('n'), v('n'))], ['log', 'script', v('double')], ['exSet', 'set', 'n', cat(v('n'), '+')], ['gone', 'root']] },
			el('x-side', {}, el('p', { slot: 'side', title: v('double') }, text(v('double')), ' ', text(v('more')))),
			comp('Child', x, { legacy: true, props: { a: 'da', b: 'db' }, ats: { a: v('more') }, script: [['assign', 'both', cat(v('a'), v('b'))], ['state', 'both', ''], ['re', 'child', v('both')], ['mount', 'child'], ['exSet', 'unused', 'b', '']] }, el('x-side', {}, el('b', { slot: v('a') }, text(v('both')))))
		),
		[['flush'], ...call('set', 'set'), ['destroy']]
	)
);

/** A legacy component with slots, in components of the renderers `r` and `x`. The content of the default slot is a snippet, which crosses. */
const slots = (kinds) => (r, x) => comp('Root', r, { legacy: true, script: [['state', 'n', '1'], ['state', 'on', 'x'], ['exSet', 'set', 'n', cat(v('n'), '+')], ['exSet', 'off', 'on', ''], ['exSet', 'again', 'on', 'x']] },
	comp('Box', x, {
		legacy: true, props: { m: 'd', show: 'x' }, ats: { m: v('n'), show: v('on') }, script: [['state', 'own', 'own'], ['exSet', 'unused', 'own', '']],
		content: [
			...(kinds.lets
				? [fill('default', { item: 'item', other: 'o' }, el('c', { title: v('item') }, text(v('n')), text(v('item')), text(v('o'))))]
				: [fill('default', {}, 'default ', el('c', { title: v('n') }, text(v('n'))), comp('In', r, { legacy: true, props: { q: 'd' }, ats: { q: v('n') }, script: [['mount', 'in']] }, el('in', {}, text(v('q')))))]),
			...(kinds.named
				? [fill('side*', { item: 'item' }, el('s', { slot: 'side' }, text(v('item')), text(v('n')))), fill('frag', { item: 'k' }, text(v('k')), el('t', {}, text(v('n'))))]
				: [])
		]
	},
	el('box', {}, slot('default', { item: v('m') }, 'unused')),
	when(v('show'), el('again', {}, slot('default', { item: cat(v('own'), v('m')), other: 'lit' }))),
	slot('side', { item: v('own') }, 'no side ', text(v('own'))),
	slot('frag', { item: v('m') }, el('f', {}, 'no frag'))),
	comp('None', x, { legacy: true, props: { m: 'd' }, ats: { m: v('n') } }, slot('default', {}, 'fallback ', el('f', {}, text(v('m')))), slot('side', {}))
);
{
	const ops = [['flush'], ...call('set', 'off', 'set', 'again', 'set'), ['destroy']];
	/** The content crosses back, so one of the two renderers needs both methods or both renderers have the methods for each other. */
	const SLOT_ONE_METHOD = [
		{ what: 'the default slot of a renderer with embed only', r: 'a', x: 'embed', mount: 'a' },
		{ what: 'the default slot of a renderer with host only', r: 'a', x: 'host', mount: 'a' }
	];
	add('slot-default', ['snippet.slots', 'construct.legacy'], 'the content of the default slot belongs to the renderer of the component that contains it, wherever it is rendered; fallback content belongs to the component with the slot', worlds(slots({}), ops, [...WORLDS, ...SLOT_ONE_METHOD]));
	add('slot-named-let', ['snippet.slots', 'construct.legacy'], 'named slots, slot elements, svelte:fragment and let: directives in components of one renderer that is not the one of the target', [
		...worlds(slots({ named: true, lets: true }), ops, WORLDS.slice(0, 2)),
		...worlds(slots({ named: true, lets: true }), ops, [{ what: 'one renderer in the DOM', r: 'z', x: 'z' }, { what: 'the DOM in a renderer', r: 'dom', x: 'dom', mount: 'a' }])
	]);
	/** Slot content that is passed on to the slot of another component. */
	const forward = (r, x) => comp('Root', r, { legacy: true, script: [['state', 'n', '1'], ['exSet', 'set', 'n', cat(v('n'), '+')]] },
		comp('Outer', x, { legacy: true, content: [fill('default', {}, el('c', {}, text(v('n'))))], script: [['state', 'n', 'outer'], ['exSet', 'unused', 'n', '']] },
			comp('Mid', r, { legacy: true, content: [fill('default', {}, el('o', {}, text(v('n'))), slot())] }, el('mid', {}, slot()))));
	add('slot-forward', ['snippet.slots'], 'slot content that a component passes on to the slot of another component keeps its renderer and its scope', worlds(forward, [['flush'], ...call('set'), ['destroy']]));
}

/* ------------------------------------------------------------------ random programs */

/** A random number generator (mulberry32). */
function rng(seed) {
	const next = () => {
		seed = (seed + 0x6d2b79f5) | 0;
		let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return { int: (n) => Math.floor(next() * n), some: (p) => next() < p, pick: (l) => l[Math.floor(next() * l.length)] };
}

/** A random program: components of both modes with all constructs. `renderer(i)` gives the renderer of the component number `i`. */
function random(seed, renderer) {
	const g = rng(seed);
	let count = 0;
	let logs = 0;
	const id = (s) => s + logs++;
	const component = (depth, parent) => {
		const i = count++;
		const root = !parent;
		const legacy = g.some(0.5);
		const r = renderer(i);
		const props = root ? {} : { a: 'da', b: 'db', w: 'dw' };
		const names = root ? ['s', 't'] : ['s', 'a', 'b', 'w'];
		const any = () => (g.some(0.7) ? v(g.pick(names)) : cat(v(g.pick(names)), g.some(0.5) ? v(g.pick(names)) : 'c'));
		const script = [['state', 's', 'S' + i], ...(root ? [['state', 't', 'x'], ['state', 'ref', '']] : [])];
		for (let k = g.int(5); k > 0; k--) {
			const kind = g.pick(legacy ? ['log', 'mount', 'gone', 're', 're'] : ['log', 'mount', 'gone', 'user', 'user', 'pre']);
			script.push(['mount', 'gone'].includes(kind) ? [kind, id(kind)] : [kind, id(kind), any()]);
		}
		if (legacy) script.push(['state', 'y', ''], ['assign', 'y', any()], ['re', id('y'), v('y')]);
		// a bound prop is assigned by the function of the exports only
		script.push(['exSet', 'change', 's', cat(v('s'), '+')]);
		if (root) script.push(['exSet', 'toggle', 't', ''], ['exSet', 'untoggle', 't', 'x'], ['exCall', 'child', 'ref', 'send'], ['exGet', 'refs', has(v('ref'))]);
		else script.push(['exSet', 'send', 'w', cat(v('w'), '*')]);
		let bound = false;
		// `y` only in texts and attributes: whether an effect that reads what a reactive statement assigns runs again in the same round is not specified
		const shown = () => (legacy && g.some(0.3) ? v('y') : any());
		const node = (d) => {
			const kind = g.pick(['text', 'el', 'el', 'comp', 'comp', 'if', ...(legacy && !root ? ['slot'] : [])]);
			if (kind === 'el') {
				const ats = { ...(g.some(0.5) && { title: shown() }), ...(g.some(0.3) && { use: { [id('act')]: any() } }), ...(g.some(0.3) && { attach: { [id('att')]: any() } }) };
				return el(g.pick(['div', 'b', 'i']), ats, ...(d > 0 ? list(d - 1) : []));
			}
			if (kind === 'if' && d > 0) return when(root ? v('t') : v(g.pick(['a', 'w'])), ...list(d - 1));
			if (kind === 'slot') return slot('default', {}, 'fallback');
			if (kind === 'comp' && depth > 0 && count < 7) {
				const self = root && !bound;
				bound ||= root;
				const at = count;
				const child = component(depth - 1, true);
				const content = child[3].legacy && g.some(0.6) ? [fill('default', {}, el('s', {}, text(any())), ...(g.some(0.4) ? [text(any())] : []))] : [];
				return comp('C' + at, child[2], { ...child[3], ats: { a: any(), ...(g.some(0.4) && { b: any() }) }, bind: { w: g.some(0.4) ? fn(cat(v(root ? 's' : 'w'), g.pick(['', '<'])), root ? 's' : 'w', cat(v('v'), '~')) : root ? 's' : 'w' }, ...(self && { self: 'ref' }), content }, ...child[4]);
			}
			return text(shown());
		};
		const list = (d) => Array.from({ length: 1 + g.int(2) }, () => node(d));
		const body = [node(2), node(2), ...(root ? [node(2), node(1)] : [])];
		return comp('C' + i, r, { legacy, props, script }, ...body);
	};
	const root = component(2, null);
	const self = js(root).includes('"self"');
	const ops = [['flush'], ...call(...Array.from({ length: 6 }, () => g.pick(['change', 'toggle', 'untoggle', 'refs', ...(self ? ['child'] : [])]))), ['destroy'], ['call', 'refs']];
	return { root, ops };
}

const RANDOM = Number(option('--random', 8));
const FIRST = Number(option('--first', 1));
for (let seed = FIRST; seed < FIRST + RANDOM; seed++) {
	const all = ['dom', 'a', 'z'];
	const pick = (salt) => (i) => all[rng(seed * 1000 + salt * 100 + i).int(3)];
	const variants = [['in the DOM', () => 'dom', undefined], ['one renderer', () => 'a', 'a'], ['renderers', pick(1), 'z'], ['other renderers', pick(2), undefined]];
	add(
		`random-${String(seed).padStart(2, '0')}`,
		['construct.bind-component', 'construct.use-attach', 'construct.legacy', 'construct.effects', 'snippet.slots'],
		'a random program with components of both modes, bindings, actions, attachments, slots and effects, with four choices of renderers: the console is the same, and every node belongs to the renderer of its component',
		variants.map(([what, renderer, mount]) => ({ what, mount, ...random(seed, renderer) }))
	);
}

/* ------------------------------------------------------------------ await */

{
	const s = (src) => ({ src });
	const plus = (a, b) => ({ add: [a, b] });
	const update = (...writes) => ({ update: writes });
	const pick = (k = 0) => ({ pick: k });
	const awaits = (name, description, program, body, list = WORLDS) => add(
		name, ['construct.async'], description,
		list.map(({ what, r, x, mount, anchor }) => ({ what, mount, anchor, root: ['Root', r, body(x, r)], program: { deriveds: [], asyncs: [], ...program } }))
	);
	awaits(
		'await-content',
		'the content is inserted when the await expressions of the mount are settled; an update that they depend on is shown at once when they are settled again, and one that they do not depend on immediately',
		{
			sources: [1, 5], deriveds: [plus(s(0), s(0))], asyncs: [plus(s(0), { lit: 1 }), s(0)], nodes: [s(0), s(1), { der: 0 }, { async: 0 }, { async: 1 }],
			inputs: [pick(1), pick(), update([1, 6]), update([0, 2]), update([1, 0]), pick(), pick(), update([1, 7]), update([0, 3], [1, 8]), pick(), pick()]
		},
		(x, r) => [['el', 'p', [['val', 0], ' ', ['val', 2]]], ['comp', 'Child', x, [['el', 'b', [['val', 3]]], ['comp', 'Deep', r, [['val', 1]]]]], ['if', 1, [['el', 'i', [['val', 0]]]]], ['el', 'u', [['val', 4]]]]
	);
	awaits(
		'await-condition',
		'an await expression as the condition of an if block with components, and updates that overtake each other',
		{
			sources: [0, 1], asyncs: [{ ite: [s(0), { lit: -1000 }, { lit: 7 }] }, s(1)], nodes: [{ async: 0 }, { async: 1 }, s(0), s(1)],
			inputs: [pick(), pick(), update([0, 1]), pick(), update([1, 2]), update([1, 3]), pick(1), update([0, 0]), pick()]
		},
		(x, r) => [['if', 0, [['comp', 'Child', x, [['el', 'b', [['val', 2]]]]], 'on']], ['el', 'p', [['val', 1]]], ['comp', 'Other', x, [['val', 3], ['comp', 'Deep', r, [['el', 'i', [['val', 3]]]]]]]]
	);
}

{
	const s = (src) => ({ src });
	const one = {
		sources: [1, 5], deriveds: [], asyncs: [{ add: [s(0), { lit: 1 }] }], nodes: [s(0), s(1), { async: 0 }],
		inputs: [{ pick: 0 }, { update: [[1, 6]] }, { update: [[0, 2]] }, { pick: 0 }, { update: [[0, 3]] }, { update: [[0, 4]] }, { pick: 0 }, { update: [[1, 0]] }]
	};
	for (const mode of ['own', 'script']) {
		add(
			`await-${mode}`,
			['construct.async'],
			`an await expression in the ${mode === 'own' ? 'template' : 'script'} of a component of another renderer than the one around it: the content after it, with elements and components, still belongs to the right renderers`,
			WORLDS.map(({ what, r, x, mount, anchor }) => ({
				what, mount, anchor, program: one,
				root: ['Root', r, [
					['el', 'p', [['val', 0]]],
					['comp', 'Child', x, [['el', 'b', [['val', 2]]], ['comp', 'Deep', r, [['el', 'i', [['val', 1]]]]], ['if', 1, [['el', 'u', [['val', 0]]]]], 'end'], mode],
					['el', 'q', [['val', 1]]], ['comp', 'Last', x, [['el', 's', [['val', 0]]]]]
				]]
			}))
		);
	}
}

/** `await` expressions in content that an update creates; `on` has the condition of each. An update never comes while a batch waits. */
for (const mode of ['own', 'script']) {
	const s = (src) => ({ src });
	const pick = { pick: 0 };
	const update = (...writes) => ({ update: writes });
	const program = {
		sources: [1, 0], deriveds: [], asyncs: [{ add: [s(0), { lit: 1 }] }, s(0)], on: [s(1), s(1)], nodes: [s(0), s(1), { async: 0 }, { async: 1 }],
		inputs: [update([0, 2]), update([1, 1]), { pick: 1 }, pick, update([0, 3]), pick, pick, update([1, 0]), update([0, 4]), update([1, 1], [0, 5]), pick, pick, update([1, 2])]
	};
	add(
		`await-created-${mode}`,
		['construct.async'],
		`await expressions in an if block that an update creates, in its elements and in the ${mode === 'own' ? 'template' : 'script'} of a component in it: the update is shown when they are settled, and all nodes belong to the right renderers`,
		WORLDS.map(({ what, r, x, mount, anchor }) => ({
			what, mount, anchor, program,
			root: ['Root', r, [
				['el', 'p', [['val', 0]]],
				['if', 1, [
					['el', 'b', [['val', 2]]],
					['comp', 'Child', x, [['el', 'i', [['val', 3]]], ['comp', 'Deep', r, [['el', 'u', [['val', 1]]]]], 'end'], mode],
					['comp', 'Last', x, [['el', 's', [['val', 0]]]]]
				]],
				['el', 'q', [['val', 1]]]
			]]
		}))
	);
}

/* ------------------------------------------------------------------ output */

const inputs = cases.flatMap((c) => c.programs.map(input));
const outputs = model(inputs);
/** @type {Map<string, string>} */
const wanted = new Map();
let at = 0;
for (const c of cases) {
	const outs = outputs.slice(at, (at += c.programs.length));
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
console.log(`${cases.length} tests, ${inputs.length} programs`);
