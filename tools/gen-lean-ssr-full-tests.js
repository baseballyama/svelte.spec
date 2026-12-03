#!/usr/bin/env node
/**
 * Generator of conformance tests for the full model of server rendering and hydration of Annex
 * D.7 (spec/93-annex-d-formal/07-ssr.md, sec-annex-d-ssr-full; formal/lean/SvelteSSR/Full*.lean).
 *
 *   node tools/gen-lean-ssr-full-tests.js [--count N] [--seed S] [--out DIR] [--model "CMD ..."] [--check]
 *
 * Three families, in tests/suite/90-formal-ssr-full/<family>-<i>/:
 *
 *   - attrs: an element with attributes outside the admissible subset of ssr_hydrate (boolean
 *     attributes, `hidden`, `translate`, names with upper case letters), whose values change
 *     between two steps. The model (`svelte-model ssr`) gives the client DOM of each step, the
 *     parsed server output, and the hydration of the server output of step 0 with the values of
 *     each step. Theorem ssr_hydrate_all (FullAttrs.lean) says that hydrating the server output
 *     adopts every node, with attribute repairs only, without the admissibility hypothesis; the
 *     generator checks that the model agrees and that the hypotheses other than admissibility
 *     hold (`svelte-model ssr-all`), and the test checks the server output, the adopted elements and the repairs.
 *   - head: a server render of components with `svelte:head` content (meta elements and titles)
 *     and `css: "injected"`. The generator expands the components into the tree of instances
 *     and asks the model (`svelte-model ssr-head`) for the head: the head content in render
 *     order with the hoisting of `svelte:head` (svelte-head.hoisted), the last title
 *     (svelte-head.title.server), one style per injected component in order of first render
 *     (css.injected.server). The test checks the server head, and `document.title` and the
 *     order of the head content on the client.
 *   - src: an element with `src` (or `srcset`) and another attribute, whose server output of step 0 is
 *     hydrated with the values of step 1, which change only `src`, then updated to step 2, which
 *     changes only the other attribute. By ssr_hydrate_state and hydrated_update_attr
 *     (FullUpdate.lean), hydration keeps the server's `src` (attr.runtime.hydration-src) and the
 *     update keeps it too, since the client value of `src` did not change (attr.runtime.update).
 *     Whether the update applies that unchanged client value is implementation-defined (Annex E),
 *     so the test leaves `src` out of the comparison after the update.
 *     The model's DOMs come from `svelte-model ssr` (`hydrated` with `svelte-model hydrate`) and
 *     `svelte-model ssr-all` (`rehydrated`).
 *   - stripped: Theorems hydrate_stripped and hydrate_stripped_no_recover (FullHead.lean): the
 *     server output with its comments removed hydrates as a target without server output
 *     (ssr.output.markers, api.hydrate.no-output-no-recover, api.hydrate.no-output): it throws
 *     hydration_failed without recover, and with it the component is mounted, so the DOM is the
 *     model's client DOM (`svelte-model ssr`, `html`) of each step.
 *
 * Everything is deterministic for a given seed. `--model` defaults to
 * formal/lean/.lake/build/bin/svelte-model (build it with `lake build` in formal/lean).
 * `--check` generates into a temporary directory and compares with the existing tests.
 */
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal', 'lean');

const { values: args } = parseArgs({
	options: {
		count: { type: 'string', default: '12' },
		seed: { type: 'string', default: '1' },
		out: { type: 'string', default: path.join(ROOT, 'tests', 'suite', '90-formal-ssr-full') },
		model: { type: 'string', default: path.join(LEAN, '.lake', 'build', 'bin', 'svelte-model') },
		check: { type: 'boolean', default: false }
	}
});

const PER_FAMILY = Number(args.count);

// Deterministic random numbers (mulberry32), as in tools/gen-lean-ssr-tests.js
function rng(seed) {
	let a = seed >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	const r = {
		next,
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		bool: (p = 0.5) => next() < p,
		pick: (xs) => xs[Math.floor(next() * xs.length)]
	};
	return r;
}

function hash(s) {
	let h = 2166136261;
	for (const c of s) h = Math.imul(h ^ c.charCodeAt(0), 16777619);
	return h >>> 0;
}

function model(cmd, input) {
	const parts = args.model.split(' ');
	return JSON.parse(execFileSync(parts[0], [...parts.slice(1), cmd], { cwd: LEAN, input: JSON.stringify(input), maxBuffer: 1 << 28 }).toString());
}

const lit = (v) => (v === null ? 'null' : typeof v === 'string' ? `'${v}'` : Array.isArray(v) ? `[${v.map(lit).join(', ')}]` : String(v));

// ---------------------------------------------------------------------------------------------
// attrs: SvelteCore abstract syntax of one element (the forms of tools/gen-lean-ssr-tests.js)

const SP = { start: 0, stop: 0 };
const J = (text, kind = 'expression') => ({ kind, span: SP, text });
const avalAst = (v) =>
	v.e !== undefined ? { expression: { expr: J(v.e), shorthand: false, span: SP } } : { chunks: { quote: 'double', chunks: [{ text: { raw: v.s, data: v.s, span: SP } }] } };
const avalSrc = (v) => (v.e !== undefined ? `={${v.e}}` : `="${v.s}"`);
const VOID = ['input'];

function elAst(name, attrs, kid) {
	return {
		element: {
			e: {
				form: 'regular',
				name,
				nameSpan: SP,
				attributes: attrs.map((a) => ({ attribute: { a: { name: a.name, nameSpan: SP, value: avalAst(a.v), span: SP } } })),
				children: kid ? [{ expressionTag: { t: { expr: J(kid), span: SP } } }] : [],
				ending: VOID.includes(name) ? 'selfClosing' : 'endTag',
				span: SP
			}
		}
	};
}

const elSrc = (name, attrs, kid) =>
	`<${name}${attrs.map((a) => ` ${a.name}${avalSrc(a.v)}`).join('')}${VOID.includes(name) ? ' />' : `>${kid ? `{${kid}}` : ''}</${name}>`}`;

/** Values of the state variables: `u` a String or null, `f` a Boolean. Attribute values are
 *  Strings or null (the client model renders an attribute only for a String value). */
// No empty String: `disabled={''}` is the known reference failure of
// tests/suite/02-markup/attr-boolean-empty-string (attr.server.boolean).
const WORDS = ['a', 'until-found', 'no', 'x y'];
const VARS = ['u', 'w', 'f'];

/** Attributes outside `attrAdm` (formal/lean/SvelteSSR/Server.lean), by element. */
const POOL = {
	input: [
		['disabled', { e: 'u' }, 'attr.server.boolean'],
		['required', { e: 'w' }, 'attr.server.boolean'],
		['readonly', { e: "f ? 'a' : null" }, 'attr.server.boolean'],
		['hidden', { e: 'u' }, 'attr.server.hidden'],
		['Title', { e: 'w' }, 'attr.server.serialize']
	],
	div: [
		['hidden', { e: 'u' }, 'attr.server.hidden'],
		['hidden', { s: 'until-found' }, 'attr.server.hidden'],
		['translate', { e: "f ? 'no' : 'yes'" }, 'attr.server.translate'],
		['translate', { e: 'w' }, 'attr.server.translate'],
		['Title', { e: 'u' }, 'attr.server.serialize']
	],
	details: [
		['open', { e: 'u' }, 'attr.server.boolean'],
		['hidden', { e: 'w' }, 'attr.server.hidden']
	]
};

function attrsProg(r) {
	const name = r.pick(Object.keys(POOL));
	const attrs = [];
	const seen = new Set();
	for (const a of POOL[name]) if (r.bool(0.6) && !seen.has(a[0])) (seen.add(a[0]), attrs.push(a));
	if (!attrs.length) attrs.push(POOL[name][0]);
	const step = () => ({ u: r.bool(0.3) ? null : r.pick(WORDS), w: r.bool(0.3) ? null : r.pick(WORDS), f: r.bool() });
	const s0 = step();
	const s1 = { ...s0 };
	for (const k of VARS) if (r.bool(0.6)) s1[k] = step()[k];
	return {
		el: name,
		attrs: attrs.map(([n, v]) => ({ name: n, v })),
		reqs: [...new Set(attrs.map((a) => a[2]))],
		kid: name === 'input' ? null : 'u',
		steps: [s0, s1]
	};
}

const CANON = `const BOOL = ['disabled', 'required', 'readonly', 'open'];

/** \`bool\`: the value of a present boolean attribute is compared as \`""\`, since the client sets
 *  it through its property (attr.runtime.boolean); the server output is compared without this. */
function canon(nodes, bool = true) {
	let out = '';
	let text = '';
	const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
	const escA = (s) => s.replace(/&/g, '&amp;').replace(/"/g, '&quot;');
	for (const n of nodes) {
		if (n.nodeType === 3) text += n.data;
		else if (n.nodeType === 1) {
			out += esc(text);
			text = '';
			const attrs = [...n.attributes].map((a) => [a.name, bool && BOOL.includes(a.name) ? '' : a.value]);
			attrs.sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
			out += '<' + n.localName + attrs.map(([k, v]) => ' ' + k + '="' + escA(v) + '"').join('') + '>' + canon(n.childNodes, bool) + '</' + n.localName + '>';
		}
	}
	return out + esc(text);
}`;

/** The model's canonical DOM with the value of each present boolean attribute replaced by the
 *  empty String, as \`canon\` of the test does: the client model of SvelteRender sets the String
 *  value as the attribute, where the property sets \`""\` (attr.runtime.boolean; a simplification
 *  of SvelteRender, sec-annex-d-render), and each attribute name in lower case. */
const normBool = (html, bool = true) =>
	html.replace(/<([a-z]+)((?: [^ =]+="[^"]*")*)>/g, (_, tag, as) => {
		// the DOM lowercases the name of an attribute set on an HTML element (DOM, setAttribute); the
		// client model of SvelteRender keeps its case
		const attrs = new Map();
		for (const [, k, v] of as.matchAll(/ ([^ =]+)="([^"]*)"/g)) attrs.set(k.toLowerCase(), bool && ['disabled', 'required', 'readonly', 'open'].includes(k.toLowerCase()) ? '' : v);
		const sorted = [...attrs].sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
		return '<' + tag + sorted.map(([k, v]) => ' ' + k + '="' + v + '"').join('') + '>';
	});

/** The names of the attributes of the start tag of `el` in HTML text, as written. */
const tagNames = (html, el) => {
	const m = new RegExp(`<${el}\\b([^>]*)>`).exec(html);
	return m ? [...m[1].matchAll(/\s([^\s=/>]+)/g)].map((x) => x[1]) : null;
};

function attrsSvelte(p) {
	const [s0, s1] = p.steps;
	const obj = (s) => `{ ${VARS.map((k) => `${k}: ${lit(s[k])}`).join(', ')} }`;
	const assigns = VARS.filter((k) => s0[k] !== s1[k]).map((k) => `${k} = S[1].${k};`);
	return `<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [${obj(s0)}, ${obj(s1)}];
${VARS.map((k) => `\tlet ${k} = $state(S[start].${k});`).join('\n')}
	const next = () => {${assigns.length ? ' ' + assigns.join(' ') + ' ' : ''}};

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output>${elSrc(p.el, p.attrs, p.kid)}</output>
<button onclick={next}>next</button>
`;
}

function attrsTest(p, expected, repair) {
	return `// Generated by tools/gen-lean-ssr-full-tests.js from the Lean model of server rendering and
// hydration (formal/lean/SvelteSSR, Annex D.7). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The canonical DOM of the model (formal/lean/SvelteRender/Command.lean, \`canon\`; comments are
 *  left out). */
${CANON}

/** The model's DOMs: \`client\`, the client rendering in each step; \`parsed\`, the server output
 *  of step 0 parsed as HTML without comments, with the values of boolean attributes as written
 *  (attr.server.boolean); \`names\`, the attribute names in the server's start tag, before parsing
 *  (attr.server.serialize); \`hydrated\`, the DOM after hydrating it; \`updated\`, the DOM after
 *  hydration and the update to step 1 (\`realizeL\` of the state that hydration leaves). The
 *  attributes are outside the admissible subset of ssr_hydrate; Theorem ssr_hydrate_all (its
 *  hypotheses other than admissibility hold) says that hydration adopts every node with
 *  attribute repairs only, and Theorems ssr_hydrate_state and hydrated_update_attr give the DOM
 *  after the update. */
const expected = ${JSON.stringify(expected, null, '\t')};

/** The model's hydration of the server output of step 0 with the values of step 1: the DOM, and
 *  whether it keeps every element. */
const repair = ${JSON.stringify(repair)};

export default defineTest({
	spec: ${JSON.stringify([...p.reqs, 'ssr.output.markers', 'api.hydrate.adopt', 'hydrate.attribute.repair'])},
	description: ${JSON.stringify(`Attributes outside the admissible subset (${p.attrs.map((a) => a.name).join(', ')} on ${p.el}): the server output, the adopted elements and the attribute repairs are those of the model (generated from the Lean model, seed ${p.seed})`)},
	kind: 'runtime',

	async test({ target, assert, flushSync, mode, instance, document }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		const { Self, hydrate, unmount, pre } = instance.api;
		assert.equal(canon(output.childNodes), mode === 'hydrate' ? expected.hydrated : expected.client[0], 'the DOM');
		// api.hydrate.adopt, Theorem ssr_hydrate_all
		if (mode === 'hydrate') assert.deepEqual([...output.querySelectorAll('*')], pre.elements, 'hydration adopts the elements');
		button.click();
		flushSync();
		// client: the DOM of step 1; hydrate: Theorems ssr_hydrate_state and hydrated_update_attr
		assert.equal(canon(output.childNodes), mode === 'hydrate' ? expected.updated : expected.client[1], 'the DOM after the update');
		if (mode === 'hydrate') {
			// the server output of step 0, hydrated with the values of step 1 (hydrate.attribute.repair)
			const d = document.createElement('div');
			document.body.appendChild(d);
			d.innerHTML = pre.html;
			const elements = [...d.querySelectorAll('output *')];
			const app = hydrate(Self, { target: d, props: { start: 1 } });
			flushSync();
			const [out] = d.querySelectorAll('output');
			assert.equal(canon(out.childNodes), repair.html, 'hydrating the server output of other values');
			if (repair.kept) assert.deepEqual([...out.querySelectorAll('*')], elements, 'the repairs keep the elements');
			await unmount(app);
			d.remove();
		}
	},

	testServer({ html, assert }) {
		// attr.server.serialize: the names in the server's start tag, before parsing lowercases them
		const m = /<${p.el}\\b([^>]*)>/.exec(html);
		assert.deepEqual(m ? [...m[1].matchAll(/\\s([^\\s=/>]+)/g)].map((x) => x[1]).sort() : null, expected.names, 'the attribute names of the server output');
		// ssr.output.markers, attr.server.boolean: the body parsed as HTML, comments aside, is the
		// DOM of the model, with the server's values of boolean attributes
		const div = document.createElement('div');
		div.innerHTML = html;
		const [output] = div.querySelectorAll('output');
		assert.equal(canon(output.childNodes, false), expected.parsed, 'the parsed server output');
	}
});
`;
}

// ---------------------------------------------------------------------------------------------
// head: components with svelte:head content and css: "injected"

function headProg(r) {
	const n = r.int(2, 4);
	const comps = [];
	for (let i = 0; i < n; i++) {
		const parts = [];
		const k = r.int(0, 3);
		for (let j = 0; j < k; j++) parts.push(r.bool(0.35) ? { title: `t${i}-${j}` } : { content: `c${i}-${j}` });
		const kids = [];
		if (i + 1 < n) for (let j = 0; j < r.int(i === 0 ? 1 : 0, 3); j++) kids.push(r.int(i + 1, n - 1));
		comps.push({ i, parts, kids, injected: r.bool(0.6), headLast: r.bool() });
	}
	return { comps };
}

/** The tree of instances of a render of component `i` (sec-svelte-head-order). */
const treeOf = (p, i) => {
	const c = p.comps[i];
	return { comp: i, injected: c.injected, ce: false, css: `c${i}`, head: c.parts, children: c.kids.map((k) => treeOf(p, k)) };
};

function compSvelte(p, i) {
	const c = p.comps[i];
	const lines = [];
	if (c.injected) lines.push('<svelte:options css="injected" />', '');
	lines.push('<script>');
	for (const k of [...new Set(c.kids)]) lines.push(`\timport C${k} from './C${k}.svelte';`);
	if (i === 0) lines.push("\timport { hydrate, unmount, flushSync } from 'svelte';", '\texport const api = { hydrate, unmount, flushSync };');
	lines.push('</script>', '');
	const head = c.parts.length
		? `<svelte:head>${c.parts.map((x) => ('title' in x ? `<title>${x.title}</title>` : `<meta name="gen" content="${x.content}" />`)).join('')}</svelte:head>`
		: '';
	const body = [`<p class="c${i}">c${i}</p>`, ...c.kids.map((k) => `<C${k} />`)].join('\n');
	// svelte-head.hoisted: the position of svelte:head in the source does not matter
	lines.push(c.headLast ? body : head, c.headLast ? head : body, '', '<style>', `\t.c${i} { color: red; }`, '</style>');
	return lines.filter((l, j, a) => !(l === '' && a[j - 1] === '')).join('\n') + '\n';
}

function headTest(p, res) {
	const contents = res.contents;
	const title = res.title ? res.title.replace(/^<title>|<\/title>$/g, '') : null;
	const styles = res.styles.map((s) => s[1]);
	const reqs = ['svelte-head.server.order'];
	if (p.comps.some((c) => c.headLast && c.kids.length && c.parts.length)) reqs.push('svelte-head.hoisted');
	if (p.comps.filter((c) => c.parts.some((x) => 'title' in x)).length || p.comps[0].kids.length) reqs.push('svelte-head.title.server');
	if (styles.length) reqs.push('css.injected.server');
	return `// Generated by tools/gen-lean-ssr-full-tests.js from the Lean model of the head of the server
// result (formal/lean/SvelteSSR/FullHead.lean, Annex D.7). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The model's head (\`svelte-model ssr-head\`): the meta elements in render order, the last
 *  title (null: none), and the components whose style sheet is injected, in order of first
 *  render. */
const contents = ${JSON.stringify(contents)};
const title = ${JSON.stringify(title)};
const styles = ${JSON.stringify(styles)};

/** The elements of a head, described: \`meta:<content>\`, \`title:<text>\`, \`style:<class>\`. */
const describe = (els) =>
	[...els].map((e) =>
		e.localName === 'meta' ? 'meta:' + e.getAttribute('content') : e.localName === 'title' ? 'title:' + e.textContent : e.localName === 'style' ? 'style:' + (/\\.(c\\d+)/.exec(e.textContent)?.[1] ?? '?') : e.localName
	);

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`The head of the server result: head content in render order with svelte:head hoisted, the last title after it, then one style per injected component (generated from the Lean model, seed ${p.seed})`)},
	kind: 'runtime',

	test({ assert, document }) {
		// svelte-head.client.order, svelte-head.title.client-several
		assert.deepEqual(describe(document.head.querySelectorAll('meta[name=gen]')), contents.map((c) => 'meta:' + c), 'the head content on the client');
		if (title !== null) assert.equal(document.title, title, 'document.title');
	},

	testServer({ head, assert }) {
		const t = document.createElement('template');
		t.innerHTML = head;
		assert.deepEqual(describe(t.content.children), [...contents.map((c) => 'meta:' + c), ...(title !== null ? ['title:' + title] : []), ...styles.map((s) => 'style:' + s)], 'the server head');
	}
});
`;
}

// ---------------------------------------------------------------------------------------------
// src: a kept server `src` after hydration and an update of another attribute

const SRC = [
	{ name: 'img-alt', el: 'img', attrs: [['src', 'u'], ['alt', 'w']], steps: [{ u: 'a.png', w: 'x' }, { u: 'b.png', w: 'x' }, { u: 'b.png', w: 'z' }] },
	{ name: 'img-srcset-title', el: 'img', attrs: [['srcset', 'u'], ['title', 'w']], steps: [{ u: 'a.png 1x', w: 'x' }, { u: 'b.png 1x', w: 'x' }, { u: 'b.png 1x', w: 'z' }] }
];

function srcSvelte(p) {
	const obj = (st) => `{ u: ${lit(st.u)}, w: ${lit(st.w)} }`;
	return `<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the three steps. */
	const S = [${p.steps.map(obj).join(', ')}];
	let u = $state(S[start].u);
	let w = $state(S[start].w);

	// the server output, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = o ? o.parentNode.innerHTML : '';
	export const api = { Self, hydrate, unmount, flushSync, pre };
</script>

<output><${p.el}${p.attrs.map(([n, e]) => ` ${n}={${e}}`).join('')} /></output>
<button onclick={() => ((u = S[2].u), (w = S[2].w))}>next</button>
`;
}

function srcTest(p, expected) {
	return `// Generated by tools/gen-lean-ssr-full-tests.js from Theorems ssr_hydrate_state and
// hydrated_update_attr (formal/lean/SvelteSSR/FullUpdate.lean, Annex D.7). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The canonical DOM of the model (formal/lean/SvelteRender/Command.lean, \`canon\`; comments are
 *  left out). */
${CANON}

/** The model's DOMs: \`hydrated\`, the server output of step 0 hydrated with the values of step 1
 *  (the server's \`${p.attrs[0][0]}\` is kept); \`updated\`, that instance updated to step 2, which changes
 *  only \`${p.attrs[1][0]}\` (\`realizeL\` of the state that hydration leaves), without \`${p.attrs[0][0]}\`:
 *  whether the update applies the unchanged client value of the kept \`${p.attrs[0][0]}\` is
 *  implementation-defined (Annex E, the NOTE after attr.runtime.hydration-src), so it is not compared. */
const expected = ${JSON.stringify(expected, null, '\t')};

export default defineTest({
	spec: ['attr.runtime.hydration-src', 'attr.runtime.update', 'hydrate.attribute.repair'],
	description: ${JSON.stringify(`Hydration keeps the server's ${p.attrs[0][0]}, and an update that changes only ${p.attrs[1][0]} updates it; the kept ${p.attrs[0][0]} is not compared after the update, which is implementation-defined (hydrate only: tests a crafted target; generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ assert, instance, document }) {
		const { Self, hydrate, unmount, flushSync, pre } = instance.api;
		const d = document.createElement('div');
		document.body.appendChild(d);
		d.innerHTML = pre;
		const app = hydrate(Self, { target: d, props: { start: 1 } });
		flushSync();
		// attr.runtime.hydration-src: the server value is kept
		assert.equal(canon(d.querySelector('output').childNodes), expected.hydrated, 'the DOM after hydration');
		d.querySelector('button').click();
		flushSync();
		// attr.runtime.update; the kept \`${p.attrs[0][0]}\` is left out (implementation-defined)
		d.querySelector('output > ${p.el}').removeAttribute('${p.attrs[0][0]}');
		assert.equal(canon(d.querySelector('output').childNodes), expected.updated, 'the DOM after the update');
		await unmount(app);
		d.remove();
	}
});
`;
}

// ---------------------------------------------------------------------------------------------
// stripped: the server output without comments

/** Programs in the abstract syntax of SvelteCore and as source, with the values of their state
 *  variables in two steps. */
const text = (x) => ({ text: { t: { raw: x, data: x, span: SP } } });
const expr = (e) => ({ expressionTag: { t: { expr: J(e), span: SP } } });
const el = (name, attrs, kids, form = 'regular') => ({
	element: {
		e: {
			form,
			name,
			nameSpan: SP,
			attributes: attrs.map(([n, e]) => ({ attribute: { a: { name: n, nameSpan: SP, value: avalAst(typeof e === 'string' ? { e } : e), span: SP } } })),
			children: kids,
			ending: name === 'meta' || name === 'img' ? 'selfClosing' : 'endTag',
			span: SP
		}
	}
});
const STRIPPED = [
	{ name: 'text', ast: [el('p', [], [expr('n')])], src: '<p>{n}</p>', steps: [{ n: 1 }, { n: 2 }] },
	{
		name: 'if',
		ast: [{ ifBlock: { b: { branches: [{ test: J('f'), body: [el('p', [], [text('yes '), expr('n')])], span: SP }], alternate: [el('p', [], [text('no')])], span: SP } } }],
		src: '{#if f}<p>yes {n}</p>{:else}<p>no</p>{/if}',
		steps: [{ f: true, n: 1 }, { f: false, n: 2 }]
	},
	{
		name: 'each',
		ast: [el('ul', [], [{ eachBlock: { b: { expression: J('xs'), context: J('x', 'pattern'), index: null, key: J('x'), body: [el('li', [], [expr('x')])], fallback: null, span: SP } } }])],
		src: '<ul>{#each xs as x (x)}<li>{x}</li>{/each}</ul>',
		steps: [{ xs: [1, 2] }, { xs: [1, 2, 3] }]
	},
	{
		name: 'head',
		ast: [el('svelte:head', [], [el('meta', [['name', { s: 'gen' }], ['content', 'c']], [])], { special: { kind: 'head' } }), el('p', [], [expr('c')])],
		// svelte:head is not allowed inside an element: it is written before the output element
		head: '<svelte:head><meta name="gen" content={c} /></svelte:head>',
		src: '<p>{c}</p>',
		steps: [{ c: 'm1' }, { c: 'm2' }]
	}
];

function strippedSvelte(p) {
	const [s0, s1] = p.steps;
	const vars = Object.keys(s0);
	const obj = (st) => `{ ${vars.map((k) => `${k}: ${lit(st[k])}`).join(', ')} }`;
	return `<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [${obj(s0)}, ${obj(s1)}];
${vars.map((k) => `\tlet ${k} = $state(S[start].${k});`).join('\n')}
	const next = () => { ${vars.map((k) => `${k} = S[1].${k};`).join(' ')} };

	// the server output, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = o ? o.parentNode.innerHTML : '';
	export const api = { Self, hydrate, unmount, flushSync, pre };
</script>

${p.head ? p.head + '\n' : ''}<output>${p.src}</output>
<button onclick={next}>next</button>
`;
}

function strippedTest(p, client) {
	return `// Generated by tools/gen-lean-ssr-full-tests.js from Theorems hydrate_stripped and
// hydrate_stripped_no_recover (formal/lean/SvelteSSR/FullHead.lean, Annex D.7). Do not edit:
// regenerate.
import { defineTest } from '#harness';

/** The canonical DOM of the model (formal/lean/SvelteRender/Command.lean, \`canon\`; comments are
 *  left out). */
${CANON}

/** The nodes without their comments (\`stripList\`, sec-hydration-markers). */
function strip(node) {
	for (const c of [...node.childNodes]) {
		if (c.nodeType === 8) c.remove();
		else strip(c);
	}
}

/** The model's client DOM (\`svelte-model ssr\`, \`html\`) in each step: by hydrate_stripped, the
 *  DOM of the recovery, which mounts the component. */
const client = ${JSON.stringify(client)};

export default defineTest({
	spec: ['ssr.output.markers', 'api.hydrate.no-output-no-recover', 'api.hydrate.no-output'],
	description: ${JSON.stringify(`The server output (${p.name}) without its comments is a target without server output: hydrating it throws hydration_failed without recover, and mounts the component with it (hydrate only: tests a crafted target; generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ assert, instance, document }) {
		const { Self, hydrate, unmount, flushSync, pre } = instance.api;
		const d = document.createElement('div');
		document.body.appendChild(d);
		d.innerHTML = pre;
		strip(d);
		// Theorem hydrate_stripped_no_recover
		assert.throws(() => hydrate(Self, { target: d, recover: false }), /hydration_failed/);
		d.innerHTML = pre;
		strip(d);
		const before = [...d.querySelectorAll('*')];
		// Theorem hydrate_stripped: with recover, the target is emptied and the component mounted
		const app = hydrate(Self, { target: d });
		flushSync();
		const [out] = d.querySelectorAll('output');
		assert.equal(canon(out.childNodes), client[0], 'the DOM of the recovery');
		assert.equal(d.querySelectorAll('output').length, 1, 'the target holds one instance');
		assert.ok(!before.some((e) => d.contains(e)), 'the elements of the target are not adopted');
		d.querySelector('button').click();
		flushSync();
		assert.equal(canon(d.querySelector('output').childNodes), client[1], 'the DOM after the update');
		await unmount(app);
		d.remove();
	}
});
`;
}

// ---------------------------------------------------------------------------------------------
// Main

function main() {
	const seed = Number(args.seed);
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-ssr-full-tests-')) : args.out;
	if (!args.check) fs.rmSync(outDir, { recursive: true, force: true });
	fs.mkdirSync(outDir, { recursive: true });
	const skipped = [];
	let written = 0;
	const write = (name, files) => {
		const dir = path.join(outDir, name);
		fs.mkdirSync(dir, { recursive: true });
		for (const [f, c] of Object.entries(files)) fs.writeFileSync(path.join(dir, f), c);
		written++;
	};

	// attrs
	const aprogs = [];
	for (let i = 0; i < PER_FAMILY; i++) {
		const p = attrsProg(rng(hash(`${seed}/attrs/${i}`)));
		p.seed = `${seed}/attrs/${i}`;
		p.name = `attrs-${String(i).padStart(3, '0')}`;
		aprogs.push(p);
	}
	const ainput = aprogs.map((p) => ({
		main: 'Main',
		components: [{ name: 'Main', props: [], fragment: [elAst(p.el, p.attrs, p.kid)] }],
		steps: p.steps.map((st) => VARS.map((k) => [k, lit(st[k])]))
	}));
	const ares = model('ssr', ainput);
	const allHyps = model('ssr-all', ainput);
	for (let i = 0; i < aprogs.length; i++) {
		const p = aprogs[i];
		const res = ares[i];
		const bad = res.error ?? res.steps?.find((s) => s.error || typeof s.html !== 'string');
		if (bad) {
			skipped.push(`${p.name}: model error ${JSON.stringify(bad)}`);
			continue;
		}
		// the hypotheses hh, hf, ht and hwf of ssr_hydrate_all and hn of ssr_hydrate_state in step 0
		// (`svelte-model ssr-all`)
		const all = allHyps[i].steps?.[0] ?? {};
		const hyps = ['healthy', 'noFailed', 'tsep', 'wf', 'idsNodup'].filter((h) => all[h] !== true);
		if (hyps.length) {
			skipped.push(`${p.name}: hypotheses of ssr_hydrate_all do not hold: ${hyps.join(', ')} (${elSrc(p.el, p.attrs, p.kid)}, ${JSON.stringify(p.steps)})`);
			continue;
		}
		if (res.steps.some((s) => s.hyps?.adm === true)) {
			skipped.push(`${p.name}: admissible (covered by ssr_hydrate)`);
			continue;
		}
		const h0 = res.steps[0].hydrated;
		const onlyAttr = (h) => h.actions.every((a) => (typeof a === 'string' ? ['claim', 'setAttr', 'removeAttr'].includes(a) : a.createText === ''));
		// Theorem ssr_hydrate_all: the hydration of the server output adopts every node, with
		// attribute repairs only, and its DOM is the client DOM
		if (h0.outcome !== 'hydrated' || !onlyAttr(h0))
			throw new Error(`${p.name}: the model contradicts ssr_hydrate_all: ${JSON.stringify(res.steps[0])}`);
		const h1 = res.steps[1].hydrated;
		if (h1.outcome !== 'hydrated') {
			skipped.push(`${p.name}: the hydration with the values of step 1 is not specified`);
			continue;
		}
		const repair = { html: h1.html, kept: onlyAttr(h1) };
		const updated = allHyps[i].steps[1]?.updated;
		if (typeof updated !== 'string') throw new Error(`${p.name}: no DOM after the update: ${JSON.stringify(allHyps[i])}`);
		const expected = {
			client: res.steps.map((s) => normBool(s.html)),
			parsed: normBool(res.steps[0].parsed, false),
			names: tagNames(res.steps[0].body, p.el).sort(),
			hydrated: normBool(h0.html),
			updated: normBool(updated)
		};
		write(p.name, {
			'main.svelte': attrsSvelte(p),
			'test.js': attrsTest(p, expected, { ...repair, html: normBool(repair.html) })
		});
	}

	// head
	const hprogs = [];
	for (let i = 0; i < PER_FAMILY; i++) {
		const p = headProg(rng(hash(`${seed}/head/${i}`)));
		p.seed = `${seed}/head/${i}`;
		p.name = `head-${String(i).padStart(3, '0')}`;
		hprogs.push(p);
	}
	const hres = model(
		'ssr-head',
		hprogs.map((p) => ({ tree: treeOf(p, 0) }))
	);
	for (let i = 0; i < hprogs.length; i++) {
		const p = hprogs[i];
		const files = { 'test.js': headTest(p, hres[i]) };
		for (const c of p.comps) files[c.i === 0 ? 'main.svelte' : `C${c.i}.svelte`] = compSvelte(p, c.i);
		write(p.name, files);
	}

	// src
	const srcIn = SRC.map((p) => ({
		main: 'Main',
		components: [{ name: 'Main', props: [], fragment: [el(p.el, p.attrs, [])] }],
		steps: p.steps.map((st) => Object.entries(st).map(([k, v]) => [k, lit(v)]))
	}));
	const srcRes = model('ssr', srcIn);
	const srcAll = model('ssr-all', srcIn);
	for (let i = 0; i < SRC.length; i++) {
		const p = SRC[i];
		const h = srcRes[i].steps?.[1]?.hydrated;
		const u = srcAll[i].steps?.[2]?.rehydrated;
		if (h?.outcome !== 'hydrated' || typeof u !== 'string') throw new Error(`src-${p.name}: model error ${JSON.stringify([srcRes[i], srcAll[i]])}`);
		const kept = new RegExp(` ${p.attrs[0][0]}="[^"]*"`);
		write(`src-${p.name}`, { 'main.svelte': srcSvelte(p), 'test.js': srcTest(p, { hydrated: h.html, updated: u.replace(kept, '') }) });
	}

	// stripped
	const sres = model(
		'ssr',
		STRIPPED.map((p) => ({ main: 'Main', components: [{ name: 'Main', props: [], fragment: p.ast }], steps: p.steps.map((st) => Object.entries(st).map(([k, v]) => [k, lit(v)])) }))
	);
	for (let i = 0; i < STRIPPED.length; i++) {
		const p = STRIPPED[i];
		const res = sres[i];
		const bad = res.error ?? res.steps?.find((s) => s.error || typeof s.html !== 'string');
		if (bad) throw new Error(`stripped-${p.name}: model error ${JSON.stringify(bad)}`);
		write(`stripped-${p.name}`, { 'main.svelte': strippedSvelte(p), 'test.js': strippedTest(p, res.steps.map((s) => s.html)) });
	}

	console.log(`${written} tests written to ${path.relative(ROOT, outDir)}${skipped.length ? `, ${skipped.length} programs skipped:` : ''}`);
	for (const s of skipped) console.log('  ' + s);
	if (args.check) {
		let d = '';
		if (!fs.existsSync(args.out)) d = `${args.out} does not exist`;
		else
			try {
				execFileSync('diff', ['-r', outDir, args.out], { stdio: 'pipe' });
			} catch (e) {
				// diff exits with 1 for differences and 2 for trouble
				d = e.stdout.toString() + e.stderr.toString() || `diff failed with status ${e.status}`;
			}
		fs.rmSync(outDir, { recursive: true, force: true });
		if (d) {
			console.log(d.slice(0, 4000));
			process.exit(1);
		}
		console.log('up to date');
	}
}

main();
