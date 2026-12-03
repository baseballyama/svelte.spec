#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-elements from the Lean model of custom
// elements and custom renderers (formal/lean/SvelteElements, Annex D.12,
// spec/93-annex-d-formal/12-elements.md).
//
//   node tools/gen-lean-elements-tests.js [--seed 1] [--count 30] [--model "<command>"] [--check]
//
// Two families:
//   host-NNN  a custom element component and a scenario of attribute writes, property writes,
//             connections, disconnections, moves, microtasks and flushes; the model gives the
//             attributes of the element, the content of its instance and its property values after
//             every step (`svelte-model elements`, mode `host`).
//   tree-NNN  a template of elements, text runs, `#if` and keyed `#each` blocks, compiled once for a
//             custom renderer and once for the DOM, with updates of its state; the model gives the
//             tree that both must show after every update (mode `tree`). The custom renderer of the
//             tests (`renderer.js`) is the node store of the model transcribed to JavaScript, so it
//             satisfies the renderer contract, and renderer independence predicts that it holds the
//             same tree as the DOM.
//
// `--model` is a shell command that reads the JSON input on stdin and writes the output of the
// `elements` command (default: formal/lean/.lake/build/bin/svelte-model elements).

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const outDir = path.join(root, 'tests/suite/90-formal-elements');

const args = process.argv.slice(2);
const opt = (name, dflt) => {
	const i = args.indexOf('--' + name);
	return i >= 0 ? args[i + 1] : dflt;
};
const seed = Number(opt('seed', '1'));
const count = Number(opt('count', '30'));
const model = opt('model', path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' elements');
const check = args.includes('--check');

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
		next,
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		chance: (p) => next() < p,
		shuffle: (xs) => {
			const a = [...xs];
			for (let i = a.length - 1; i > 0; i--) {
				const j = Math.floor(next() * (i + 1));
				[a[i], a[j]] = [a[j], a[i]];
			}
			return a;
		}
	};
}

function runModel(input) {
	const out = execSync(model, { input: JSON.stringify(input), encoding: 'utf8', shell: '/bin/sh', cwd: root });
	return JSON.parse(out);
}

/** A value code of the model (`Val.ofCode`) as JavaScript source. */
function jsOf(code) {
	if (code === 'u') return 'undefined';
	if (code === 'n') return 'null';
	if (code === 'true' || code === 'false' || code === 'NaN') return code;
	if (code.startsWith('i:')) return code.slice(2);
	if (code.startsWith('s:')) return JSON.stringify(code.slice(2));
	if (code.startsWith('a:')) return '[' + code.slice(2) + ']';
	throw new Error('bad code ' + code);
}

const lower = (s) => s.toLowerCase();

/* ------------------------------------------------------------------ host */

const PROP_NAMES = ['a', 'n', 'flag', 'fooBar', 'label', 'extra'];
const TYPES = [null, 'String', 'Number', 'Boolean', 'Object'];
const FALLBACKS = [null, 's:x', 'i:3', 'true', 'false'];
const PROP_VALUES = ['u', 'n', 'true', 'false', 'i:0', 'i:7', 's:', 's:q', 's:007'];
const ATTR_VALUES = ['7', '007', '', 'x', ' 5 ', '-3', 'true', 'false', 'null', '"q"'];
const JSON_VALUES = ['5', 'true', 'null', '"q"', ''];
const UNKNOWN_ATTR = 'data-x';

function genHostScenario(rng) {
	const pool = rng.shuffle(PROP_NAMES);
	const nConf = rng.int(1, 3);
	const config = [];
	for (let i = 0; i < nConf; i++) {
		const name = pool[i];
		config.push({
			name,
			attribute: rng.chance(0.25) ? 'data-' + lower(name) : null,
			reflect: rng.chance(0.55),
			type: rng.pick(TYPES)
		});
	}
	const declared = [];
	for (const c of config) if (rng.chance(0.75)) declared.push({ name: c.name, fallback: rng.pick(FALLBACKS) });
	if (rng.chance(0.5)) declared.push({ name: pool[nConf], fallback: rng.pick(FALLBACKS) });
	if (declared.length === 0) declared.push({ name: pool[nConf], fallback: rng.pick(FALLBACKS) });
	const boolBindings = declared.filter((d) => d.fallback === 'true' || d.fallback === 'false').map((d) => d.name);
	// the props definition, as the model computes it (used only to choose attribute values)
	const defs = config.map((c) => ({
		...c,
		type: c.type ?? (boolBindings.includes(c.name) ? 'Boolean' : null)
	}));
	for (const d of declared) if (!defs.some((x) => x.name === d.name)) defs.push({ name: d.name, attribute: null, reflect: false, type: null });
	const observed = defs.map((d) => lower(d.attribute ?? d.name));
	const propFor = (a) => {
		for (const d of defs) {
			if (d.attribute != null ? d.attribute === a : lower(d.name) === a) return d;
		}
		return null;
	};
	const attrNames = [...new Set([...observed, UNKNOWN_ATTR, ...defs.filter((d) => d.attribute).map((d) => lower(d.name))])];
	const propNames = [...defs.map((d) => d.name), 'zz'];

	const steps = [];
	let connected = false;
	let created = false;
	const n = rng.int(7, 11);
	for (let i = 0; i < n; i++) {
		if (!created && i >= 2) {
			if (!connected) {
				steps.push({ op: 'connect' });
				connected = true;
			}
			steps.push({ op: 'settle' });
			created = true;
			continue;
		}
		const r = rng.next();
		if (r < 0.28) {
			const name = rng.pick(attrNames);
			const d = propFor(name);
			const value = d && (d.type === 'Object' || d.type === 'Array') ? rng.pick(JSON_VALUES) : rng.pick(ATTR_VALUES);
			steps.push({ op: 'setAttr', name, value });
		} else if (r < 0.36) {
			steps.push({ op: 'removeAttr', name: rng.pick(attrNames) });
		} else if (r < 0.6) {
			steps.push({ op: 'setProp', name: rng.pick(propNames), value: rng.pick(PROP_VALUES) });
		} else if (r < 0.7) {
			if (connected) {
				steps.push({ op: rng.chance(0.5) ? 'move' : 'disconnect' });
				if (steps.at(-1).op === 'disconnect') connected = false;
			} else {
				steps.push({ op: 'connect' });
				connected = true;
			}
		} else if (r < 0.88) {
			steps.push({ op: 'settle' });
			if (connected) created = true;
		} else {
			steps.push({ op: 'flush' });
		}
	}
	if (!steps.some((s) => s.op === 'settle')) steps.push({ op: 'settle' });
	return { config, declared, boolBindings, steps, observe: propNames, defs };
}

function hostRequirements(sc, out) {
	const reqs = new Set();
	const has = (op) => sc.steps.some((s) => s.op === op);
	const results = out.steps;
	let inst = false;
	for (let i = 0; i < sc.steps.length; i++) {
		const s = sc.steps[i];
		const before = inst;
		inst = results[i].content !== null;
		const obs = out.observedAttributes.includes(lower(s.name ?? ''));
		if (s.op === 'setAttr' && obs && !before) reqs.add('ce.attr.change-before');
		if (s.op === 'setAttr' && obs && before) reqs.add('ce.attr.change');
		if (s.op === 'setAttr' && !obs && before) reqs.add('ce.attr.unobserved');
		if (s.op === 'removeAttr' && obs && before) reqs.add('ce.attr.change');
		if (s.op === 'setProp' && s.name === 'zz') reqs.add('ce.prop.expando');
		if (s.op === 'setProp' && s.name !== 'zz' && !before) reqs.add('ce.prop.set-before');
		if (s.op === 'setProp' && before && sc.declared.some((d) => d.name === s.name)) reqs.add('ce.prop.set-sync');
		if (s.op === 'setProp' && before && s.name !== 'zz' && !sc.declared.some((d) => d.name === s.name))
			reqs.add('ce.prop.set-undeclared');
		if (s.op === 'move' && before && inst) reqs.add('ce.lifecycle.move');
		if (s.op === 'settle' && before && !inst) reqs.add('ce.lifecycle.destroy');
		if (s.op === 'settle' && !before && inst) {
			reqs.add(results[i].content.gen > 0 ? 'ce.lifecycle.reconnect' : 'ce.lifecycle.attributes');
		}
	}
	const defs = out.definition;
	const reflectedDeclared = defs.filter((d) => d.reflect && sc.declared.some((x) => x.name === d.name));
	if (reflectedDeclared.length && results.some((r) => r.content !== null)) reqs.add('ce.reflect.initial');
	if (reflectedDeclared.length && (has('setAttr') || has('setProp'))) reqs.add('ce.reflect.update');
	if (sc.steps.some((s) => s.op === 'setAttr' && s.name === UNKNOWN_ATTR)) reqs.add('ce.lifecycle.unknown-attributes');
	if (sc.boolBindings.some((b) => sc.config.some((c) => c.name === b && c.type === null)))
		reqs.add('ce.compile.boolean-inference');
	for (const d of defs) {
		if (!sc.steps.some((s) => (s.op === 'setAttr' || s.op === 'removeAttr') && lower(s.name) === lower(d.attribute ?? d.name)))
			continue;
		reqs.add(
			d.type === 'Number'
				? 'ce.attr.type-number'
				: d.type === 'Boolean'
					? 'ce.attr.type-boolean'
					: d.type === 'Object' || d.type === 'Array'
						? 'ce.attr.type-json'
						: 'ce.attr.type-string'
		);
		reqs.add(d.attribute ? 'ce.attr.name-configured' : 'ce.attr.name-default');
	}
	reqs.add('ce.class.observed-attributes');
	reqs.add('ce.prop.get');
	return [...reqs].sort();
}

function hostFiles(id, sc, out, label) {
	const tag = 'ce-f-el-' + id;
	const props = sc.config
		.map((c) => {
			const parts = [];
			if (c.attribute) parts.push(`attribute: ${JSON.stringify(c.attribute)}`);
			if (c.reflect) parts.push('reflect: true');
			if (c.type) parts.push(`type: ${JSON.stringify(c.type)}`);
			return `${/^[a-zA-Z_$][\w$]*$/.test(c.name) ? c.name : JSON.stringify(c.name)}: { ${parts.join(', ')} }`;
		})
		.join(', ');
	const destructure = sc.declared.map((d) => (d.fallback === null ? d.name : `${d.name} = ${jsOf(d.fallback)}`));
	const restKeys = new Set([
		...out.definition.filter((d) => !sc.declared.some((x) => x.name === d.name)).map((d) => d.name),
		UNKNOWN_ATTR,
		...sc.defs.map((d) => lower(d.name))
	]);
	for (const r of out.steps) if (r.content) for (const [k] of r.content.rest) restKeys.add(k);
	for (const d of sc.declared) restKeys.delete(d.name);
	const keys = [...restKeys].sort();
	const child = `<svelte:options customElement={{ tag: '${tag}', props: { ${props} } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ${JSON.stringify(keys)};
</script>

<script>
	let { ${[...destructure, '...rest'].join(', ')} } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{${sc.declared.map((d) => `'${d.name}=' + show(${d.name})`).join(" + '|' + ")}}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
`;
	const main = `<script>\n\timport './Child.svelte';\n</script>\n`;
	const expected = out.steps.map((r) => ({
		attrs: r.attrs,
		content: r.content && {
			gen: r.content.gen,
			values: r.content.values.map(([k, v]) => k + '=' + v).join('|'),
			rest: r.content.rest.map(([k, v]) => k + '=' + v).join(',')
		},
		props: r.props
	}));
	const reqs = hostRequirements(sc, out);
	const test = `// Generated by tools/gen-lean-elements-tests.js from the Lean model of custom elements
// (formal/lean/SvelteElements, Annex D.12). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The steps of the scenario (sec-annex-d-elements-tests). */
const steps = ${JSON.stringify(sc.steps)};

/** After each step, as the model computes it: the attributes of the element (sorted), the
 *  content of the hosted instance (null without one: its generation, its declared props and the
 *  other props it receives) and the values of the properties of the element. */
const expected = ${JSON.stringify(expected)};

const show = (v) => typeof v + ':' + String(v);
const value = (c) =>
	c === 'u' ? undefined : c === 'n' ? null : c === 'true' ? true : c === 'false' ? false : c.startsWith('i:') ? Number(c.slice(2)) : c.slice(2);

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`A custom element host follows the model through attribute and property writes, connections, microtasks and flushes (generated from the Lean model, seed ${label}; client only: custom element classes exist only on the client)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('${tag}');
		const other = document.createElement('div');
		document.body.append(other);
		for (let i = 0; i < steps.length; i++) {
			const s = steps[i];
			if (s.op === 'setAttr') el.setAttribute(s.name, s.value);
			else if (s.op === 'removeAttr') el.removeAttribute(s.name);
			else if (s.op === 'setProp') el[s.name] = value(s.value);
			else if (s.op === 'connect') document.body.append(el);
			else if (s.op === 'disconnect') el.remove();
			else if (s.op === 'move') (el.parentNode === other ? document.body : other).append(el);
			else if (s.op === 'settle') await new Promise((r) => setTimeout(r, 0));
			else if (s.op === 'flush') flushSync();
			const e = expected[i];
			const at = 'step ' + i + ' (' + JSON.stringify(s) + ')';
			const attrs = [...el.attributes].map((a) => [a.name, a.value]).sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
			assert.deepEqual(attrs, e.attrs, 'attributes after ' + at);
			const root = el.shadowRoot;
			if (e.content === null) assert.equal(root.innerHTML, '', 'no instance after ' + at);
			else {
				assert.equal(root.querySelector('i')?.textContent, String(e.content.gen + 1), 'instance after ' + at);
				assert.equal(root.querySelector('p')?.textContent, e.content.values, 'declared props after ' + at);
				assert.equal(root.querySelector('q')?.textContent, e.content.rest, 'other props after ' + at);
			}
			for (const [k, v] of e.props) assert.equal(show(el[k]), v, 'property ' + k + ' after ' + at);
		}
		el.remove();
		other.remove();
	}
});
`;
	return { 'Child.svelte': child, 'main.svelte': main, 'test.js': test };
}

/* ------------------------------------------------------------------ tree */

const SCALARS = ['i:0', 'i:5', 's:a', 's:bc', 'n'];

function genArray(rng) {
	const xs = rng.shuffle([1, 2, 3, 4, 5]).slice(0, rng.int(0, 4));
	return 'a:' + xs.join(',');
}

function genNode(rng, depth) {
	const r = rng.next();
	if (r < 0.25 || depth > 1) {
		const parts = [];
		const n = rng.int(1, 2);
		for (let i = 0; i < n; i++) parts.push(rng.chance(0.5) ? { var: 'x' } : { lit: rng.pick(['s:t', 's:u-v']) });
		return { text: parts };
	}
	if (r < 0.45) return { el: 'row', attrs: [['data-n', { var: 'x' }]], children: [{ text: [{ var: 'x' }] }] };
	if (r < 0.7)
		return {
			if: 'b',
			yes: [{ el: 'cell', attrs: [['k', { var: 'x' }]], children: [{ text: [{ lit: 's:yes' }] }] }],
			no: rng.chance(0.5) ? [{ text: [{ lit: 's:no' }] }] : []
		};
	return { each: 'xs', body: [{ el: 'leaf', attrs: [['k', { var: 'item' }]], children: [{ text: [{ var: 'item' }] }] }] };
}

function genTree(rng) {
	const children = [];
	const n = rng.int(1, 4);
	for (let i = 0; i < n; i++) children.push(genNode(rng, 1));
	const template = [{ el: 'box', attrs: [['k', { var: 'x' }], ['label', { lit: 's:L' }]], children }];
	const nsteps = rng.int(3, 5);
	const scopes = [];
	for (let i = 0; i < nsteps; i++) {
		scopes.push([
			['x', rng.pick(SCALARS)],
			['b', rng.pick(['true', 'false'])],
			['xs', genArray(rng)]
		]);
	}
	return { template, scopes };
}

const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

function markup(nodes) {
	return nodes
		.map((t) => {
			if (t.text)
				return t.text.map((p) => (p.var ? `{${p.var}}` : esc(jsOf(p.lit).slice(1, -1)))).join('');
			if (t.el) {
				const attrs = t.attrs.map(([k, e]) => (e.var ? ` ${k}={${e.var}}` : ` ${k}="${esc(jsOf(e.lit).slice(1, -1))}"`)).join('');
				return `<${t.el}${attrs}>${markup(t.children)}</${t.el}>`;
			}
			if (t.if) return `{#if ${t.if}}${markup(t.yes)}${t.no.length ? `{:else}${markup(t.no)}` : ''}{/if}`;
			if (t.each) return `{#each ${t.each} as item (item)}${markup(t.body)}{/each}`;
			throw new Error('bad node');
		})
		.join('');
}

function features(nodes, acc = new Set()) {
	for (const t of nodes) {
		if (t.if) {
			acc.add('if');
			features(t.yes, acc);
			features(t.no, acc);
		} else if (t.each) {
			acc.add('each');
			features(t.body, acc);
		} else if (t.el) features(t.children, acc);
	}
	return acc;
}

function treeRequirements(tr) {
	const reqs = new Set(['renderer.tree.elements', 'renderer.tree.text', 'renderer.attr.value-as-is', 'renderer.mount.target', 'renderer.mount.unmount']);
	const xs = tr.scopes.map((s) => s[0][1]);
	if (new Set(xs).size > 1) {
		reqs.add('renderer.tree.text-update');
		reqs.add('renderer.attr.update');
	}
	if (xs.slice(1).includes('n')) reqs.add('renderer.attr.nullish');
	const f = features(tr.template);
	if (f.has('if') || f.has('each')) reqs.add('renderer.construct.blocks');
	if (f.has('each')) {
		const arrs = tr.scopes.map((s) => s[2][1].slice(2).split(',').filter(Boolean));
		for (let i = 1; i < arrs.length; i++) {
			const kept = arrs[i].filter((k) => arrs[i - 1].includes(k));
			const before = arrs[i - 1].filter((k) => kept.includes(k));
			if (kept.length > 1 && kept.join() !== before.join()) reqs.add('renderer.construct.keyed-each');
		}
	}
	return [...reqs].sort();
}

const RENDERER = `// The node store of the Lean model (formal/lean/SvelteElements/Store.lean) as a custom renderer:
// nodes are plain objects with a kind, ordered children and a parent, and every method is the
// store operation of sec-renderer-objects (inserting a fragment inserts its children in order).
// Generated by tools/gen-lean-elements-tests.js. Do not edit: regenerate.

const renderer = {
	createFragment() {
		return { type: 'fragment', children: [], parent: null };
	},
	createElement(name) {
		return { type: 'element', name, attributes: new Map(), children: [], parent: null };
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
		node.data = text;
	},
	getAttribute(element, name) {
		return element.attributes.has(name) ? element.attributes.get(name) : null;
	},
	setAttribute(element, name, value) {
		element.attributes.set(name, value);
	},
	removeAttribute(element, name) {
		element.attributes.delete(name);
	},
	hasAttribute(element, name) {
		return element.attributes.has(name);
	},
	getFirstChild(node) {
		return node.children[0] ?? null;
	},
	getLastChild(node) {
		return node.children[node.children.length - 1] ?? null;
	},
	getNextSibling(node) {
		const p = node.parent;
		if (!p) return null;
		return p.children[p.children.indexOf(node) + 1] ?? null;
	},
	getParent(node) {
		return node.parent;
	},
	insert(parent, node, anchor) {
		if (node.type === 'fragment') {
			for (const child of [...node.children]) this.insert(parent, child, anchor);
			return;
		}
		this.remove(node);
		const i = anchor == null ? -1 : parent.children.indexOf(anchor);
		if (i < 0) parent.children.push(node);
		else parent.children.splice(i, 0, node);
		node.parent = parent;
	},
	remove(node) {
		const p = node.parent;
		if (!p) return;
		p.children.splice(p.children.indexOf(node), 1);
		node.parent = null;
	},
	addEventListener() {},
	removeEventListener() {}
};

export default renderer;

const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
const show = (v) => (typeof v === 'string' ? v : '[' + typeof v + ' ' + String(v) + ']');

/** The serialization of the model (Concrete.lean, \`ser\`): comments omitted, attributes sorted. */
export function serialize(node) {
	if (node.type === 'text') return esc(node.data);
	if (node.type === 'comment') return '';
	if (node.type === 'fragment') return node.children.map(serialize).join('');
	const attrs = [...node.attributes.keys()].sort().map((k) => ' ' + k + '="' + esc(show(node.attributes.get(k))) + '"');
	return '<' + node.name + attrs.join('') + '>' + node.children.map(serialize).join('') + '</' + node.name + '>';
}

/** The same serialization of DOM nodes (attribute values are Strings). */
export function serializeDom(node) {
	if (node.nodeType === 3) return esc(node.data);
	if (node.nodeType !== 1) return [...node.childNodes].map(serializeDom).join('');
	const attrs = node.getAttributeNames().sort().map((k) => ' ' + k + '="' + esc(node.getAttribute(k)) + '"');
	return '<' + node.localName + attrs.join('') + '>' + [...node.childNodes].map(serializeDom).join('') + '</' + node.localName + '>';
}

/** The elements named \`name\`, in tree order. */
export function findAll(node, name, out = []) {
	if (node.type === 'element' && node.name === name) out.push(node);
	for (const c of node.children ?? []) findAll(c, name, out);
	return out;
}
`;

function treeFiles(id, tr, out, label) {
	const init = tr.scopes[0];
	const decls = init.map(([x, c]) => `\tlet ${x} = $state(${jsOf(c)});`).join('\n');
	const steps = tr.scopes
		.slice(1)
		.map((sc) => `\t\t() => { ${sc.map(([x, c]) => `${x} = ${jsOf(c)};`).join(' ')} }`)
		.join(',\n');
	const body = markup(tr.template);
	const comp = (opt) => `<svelte:options customRenderer=${opt} />

<script>
${decls}
	const steps = [
${steps}
	];
	export function step(i) {
		steps[i]();
	}
</script>

${body}
`;
	const reqs = treeRequirements(tr);
	const test = `// Generated by tools/gen-lean-elements-tests.js from the Lean model of custom renderers
// (formal/lean/SvelteElements, Annex D.12). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The tree after mounting and after each update, as the model computes it, serialized as the
 *  custom renderer holds it (non-String attribute values as [type value]) and as the DOM holds it. */
const expected = ${JSON.stringify(out.steps)};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`The same template rendered with a custom renderer that satisfies the renderer contract and with the DOM shows the tree of the model after mounting and after each update (generated from the Lean model, seed ${label}; client only: the component is mounted with the renderer option)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },

	async test({ module, assert, flushSync, target }) {
		const { svelte, R, Scene, SceneDom } = module;
		const r = R.default;
		const root = r.createFragment();
		const custom = svelte.mount(Scene, { target: root, renderer: r });
		const dom = svelte.mount(SceneDom, { target });
		flushSync();
		const leaves = () => new Map(R.findAll(root, 'leaf').map((n) => [n.attributes.get('k'), n]));
		const domLeaves = () => new Map([...target.querySelectorAll('leaf')].map((n) => [n.getAttribute('k'), n]));
		for (let i = 0; i < expected.length; i++) {
			const kept = leaves();
			const keptDom = domLeaves();
			if (i > 0) {
				custom.step(i - 1);
				dom.step(i - 1);
				flushSync();
			}
			assert.equal(R.serialize(root), expected[i].custom, 'custom renderer at step ' + i);
			assert.equal([...target.childNodes].map(R.serializeDom).join(''), expected[i].dom, 'DOM at step ' + i);
			for (const [k, n] of leaves()) if (kept.has(k)) assert.equal(n, kept.get(k), 'item ' + k + ' kept at step ' + i);
			for (const [k, n] of domLeaves()) if (keptDom.has(k)) assert.equal(n, keptDom.get(k), 'DOM item ' + k + ' kept at step ' + i);
		}
		svelte.unmount(custom);
		svelte.unmount(dom);
		flushSync();
		assert.equal(R.serialize(root), '');
		assert.equal(root.children.length, 0);
	}
});
`;
	return {
		'Scene.svelte': comp('"./renderer.js"'),
		'SceneDom.svelte': comp('{null}'),
		'renderer.js': RENDERER,
		'main.svelte.js': `export { default as Scene } from './Scene.svelte';\nexport { default as SceneDom } from './SceneDom.svelte';\nexport * as R from './renderer.js';\nexport * as svelte from 'svelte';\n`,
		'test.js': test
	};
}

/* ------------------------------------------------------------------ main */

const files = new Map();
const rng = rngOf(seed);
for (let i = 0; i < count; i++) {
	const id = String(i).padStart(3, '0');
	for (let attempt = 0; ; attempt++) {
		const sc = genHostScenario(rng);
		const out = runModel({ mode: 'host', config: sc.config, declared: sc.declared, boolBindings: sc.boolBindings, steps: sc.steps, observe: sc.observe });
		if (out.error || out.steps.some((s) => s.error)) continue;
		for (const [f, src] of Object.entries(hostFiles(id, sc, out, `${seed}/host/${i}`))) files.set(`host-${id}/${f}`, src);
		break;
	}
}
const treeCount = Math.ceil(count * 2 / 3);
for (let i = 0; i < treeCount; i++) {
	const id = String(i).padStart(3, '0');
	const tr = genTree(rng);
	const out = runModel({ mode: 'tree', template: tr.template, steps: tr.scopes });
	if (out.error) throw new Error(out.error);
	for (const [f, src] of Object.entries(treeFiles(id, tr, out, `${seed}/tree/${i}`))) files.set(`tree-${id}/${f}`, src);
}

if (check) {
	let bad = 0;
	for (const [f, src] of files) {
		const p = path.join(outDir, f);
		if (!fs.existsSync(p) || fs.readFileSync(p, 'utf8') !== src) {
			console.error('differs: ' + f);
			bad++;
		}
	}
	if (bad) process.exit(1);
	console.log(`${files.size} files up to date`);
} else {
	fs.rmSync(outDir, { recursive: true, force: true });
	for (const [f, src] of files) {
		const p = path.join(outDir, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, src);
	}
	console.log(`wrote ${files.size} files to ${path.relative(root, outDir)}`);
}
