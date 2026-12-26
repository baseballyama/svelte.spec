#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-pkg-19-custom-elements-07 from the Lean
// model of formal/lean/SvelteElements/Pkg19CustomElements07*.lean: the attributes of custom elements in
// a template over sequences of values, definitions and events (Annex D.12).
//
//   node tools/lean-packages/19-custom-elements-07.js [--check] [--model "<command>"]
//
// A page test is a template with custom elements, classes of custom elements, and a program: definitions,
// new values of the state, and events. The model gives, after every step, the values that the setters
// received (with `$effect.tracking()` and the state that they read), the changes of observed attributes,
// the handlers that an event called, and the attributes and own properties of the elements. A spread test
// applies a sequence of objects to one element.
// A page test with `dyn` has one element whose `is` attribute has an expression.
// The scenarios in `PAGES` and `SPREADS` each aim at some requirements; the others are random.
// The tests avoid these defects of the reference: names with upper-case letters in a spread (Annex F
// sec-annex-f-ce-spread-case), strings, null and undefined in a spread for a setter of an element with `is`
// (sec-annex-f-ce-spread-is), an expression whose value is the same after a change of its state, which
// the reference applies again, and an object for a built-in element while its `is` has no value.
// They also avoid what is implementation-defined (Annex E): null for a key that a spread no longer has and that
// was always undefined, and the order of the setters of several such keys.
// `--model` is a shell command that reads the JSON input on stdin (default:
// formal/lean/.lake/build/bin/svelte-model elements-pkg-19-custom-elements-07).

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const KEY = '19-custom-elements-07';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const outDir = path.join(root, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
const modelArg = args.indexOf('--model');
const model =
	modelArg >= 0
		? args[modelArg + 1]
		: path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' elements-pkg-' + KEY;
const RANDOM_PAGES = 12;
const RANDOM_SPREADS = 6;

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

const run = (input) => {
	const out = JSON.parse(execSync(model, { input: JSON.stringify(input), maxBuffer: 1 << 26 }).toString());
	if (out.error || !out.steps) throw new Error(JSON.stringify(out) + '\n' + JSON.stringify(input));
	return out.steps;
};

// The objects of the programs: `o:1`, `o:2`, `a:1:1,2`, `f:1`, `f:2` (`JV.ofCode` of the model).
const VALUES = `	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
`;

/** A value code of the model as JavaScript source. */
function jsOf(code) {
	if (code === 'u') return 'undefined';
	if (code === 'n') return 'null';
	const rest = code.slice(2);
	switch (code.slice(0, 2)) {
		case 'b:':
		case 'i:':
			return rest;
		case 's:':
			return JSON.stringify(rest);
		case 'a:':
			return 'a1';
		default:
			return code[0] + rest;
	}
}
/** ToString of a value in a template with several chunks. */
const textOf = (code) =>
	code === 'u' || code === 'n' ? '' : { o: '[object Object]', a: '1,2', f: '() => ' + code.slice(2) }[code[0]] ?? code.slice(2);

/** The source of a member of a class. */
function memberJs([name, setter, ...rest], own) {
	if (setter === undefined) return `${name}() {}`;
	if (setter === null) return `get ${name}() { return 'got'; }`;
	const logs = setter.map((p) => ` console.log('${name}=' + code(${p === 'tracking' ? '$effect.tracking()' : 's' + p}));`).join('');
	const body = `console.log('${name}=' + code(v));${logs}`;
	return own
		? `Object.defineProperty(this, '${name}', { configurable: true, set(v) { ${body} } });`
		: `set ${name}(v) { ${body} }`;
}

/** The source of a call of `customElements.define`. */
function defineJs(d) {
	let base = { button: 'HTMLButtonElement', div: 'HTMLDivElement' }[d.extends] ?? 'HTMLElement';
	for (const layer of d.layers.slice(1).reverse()) base = `(class extends ${base} {\n${layer.map((m) => `\t\t\t${memberJs(m)}\n`).join('')}\t\t})`;
	const body = [
		...(d.observed?.length
			? [`static observedAttributes = ${JSON.stringify(d.observed)};`, "attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }"]
			: []),
		...(d.own?.length ? [`constructor() { super(); ${d.own.map((m) => memberJs(m, true)).join(' ')} }`] : []),
		...(d.layers[0] ?? []).map((m) => memberJs(m))
	];
	const options = d.extends ? `, { extends: '${d.extends}' }` : '';
	return `customElements.define('${d.name}', class extends ${base} {\n${body.map((l) => '\t\t\t' + l + '\n').join('')}\t\t}${options})`;
}

/** The source of an attribute. */
function itemJs(i) {
	if (i.handler) return `${i.name}={() => console.log('call ${i.handler}')}`;
	if (!i.expr) return i.text === null ? i.name : `${i.name}="${i.text}"`;
	const e = i.expr;
	if (e.cat) return `${i.name}="${e.cat.map((p) => (typeof p === 'string' ? p : `{s${p}}`)).join('')}"`;
	return `${i.name}={${e.tracking ? '$effect.tracking()' : e.lit ? jsOf(e.lit) : e.sig !== undefined ? 's' + e.sig : 'd' + e.der}}`;
}

const testHead = (spec, description) => `import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(description + '; client only: a server has no registry of custom elements)')},
	kind: 'runtime',
	modes: ['client'],

`;

// ---- Mode `page` ----

/** @returns {Record<string, string>} */
function pageFiles(id, sc) {
	// the registry is shared by the tests of a worker
	const prefix = 'x-f1907' + id.replace(/[^a-z0-9]/g, '');
	const nameOf = (n) => (n.startsWith('$') ? prefix + '-' + n.slice(1) : n);
	// a value `s:$b` is the name of a class
	const valOf = (c) => (c.startsWith('s:$') ? 's:' + nameOf(c.slice(2)) : c);
	const vals = sc.vals.map(valOf);
	const program = sc.steps.map((s) => (s.vals ? { ...s, vals: s.vals.map(valOf) } : s));
	const input = {
		mode: sc.dyn ? 'is' : 'page',
		vals,
		ders: sc.ders ?? [],
		els: sc.els.map((e) => ({ ...e, name: nameOf(e.name), ...(e.is !== undefined && { is: nameOf(e.is) }) })),
		defs: sc.defs.map((d) => ({ ...d, name: nameOf(d.name) })),
		steps: [
			...sc.before.map((def) => ({ op: 'define', def })),
			...sc.els.map((_, el) => ({ op: 'mount', el })),
			...program
		]
	};
	const out = run(input);
	const first = sc.before.length + sc.els.length;
	const expected = [{ log: out.slice(0, first).flatMap((o) => o.log), els: out[first - 1].els }, ...out.slice(first)];
	const flat = expected.map((o) => [o.log, ...o.els.map((e) => [Object.fromEntries(e.attrs), Object.fromEntries(e.own)])]);
	const files = {};
	files['main.svelte'] = `<script module>
${VALUES}${vals.map((v, i) => `\tlet s${i} = $state.raw(${jsOf(v)});\n`).join('')}${(sc.ders ?? []).map((k, i) => `\tconst d${i} = $derived(s${k} % 2);\n`).join('')}	const define = [
${input.defs.map((d) => `\t\t() => ${defineJs(d)}`).join(',\n')}
	];
${sc.before.map((d) => `\tdefine[${d}]();\n`).join('')}</script>

<script>
	export const steps = [
${program
	.map((s) => {
		if (s.op === 'define') return `\t\t() => define[${s.def}](),\n`;
		if (s.op === 'fire') return `\t\t(els) => els[${s.el}].dispatchEvent(new Event('${s.type}', { bubbles: true, composed: true })),\n`;
		return `\t\t() => { ${s.vals.map((v, i) => `s${i} = ${jsOf(v)};`).join(' ')} },\n`;
	})
	.join('')}	];
	export { code };
</script>

${input.els.map((e) => `<${[e.name, ...(e.is !== undefined ? [`is="${e.is}"`] : []), ...e.items.map(itemJs)].join(' ')}></${e.name}>\n`).join('')}`;
	files['test.js'] = `${testHead(sc.spec, `The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario ${id}`)}	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = ${JSON.stringify(flat, null, '\t').replace(/\n/g, '\n\t\t')};
		const els = [...target.children];
		const state = () => [
			logs.splice(0),
			...els.map((el) => [
				Object.fromEntries([...el.attributes].map((a) => [a.name, a.value])),
				Object.fromEntries(
					Object.entries(Object.getOwnPropertyDescriptors(el)).filter(([n, d]) => 'value' in d && !n.startsWith('__')).map(([n, d]) => [n, instance.code(d.value)])
				)
			])
		];
		assert.deepEqual(state(), expected[0], 'after the mount');
		for (const [i, step] of instance.steps.entries()) {
			step(els);
			flushSync();
			assert.deepEqual(state(), expected[i + 1], 'after step ' + i);
		}
	}
});
`;
	return files;
}

const sig = (name, i) => ({ name, expr: { sig: i } });
const lit = (name, code) => ({ name, expr: { lit: code } });
const text = (name, t = null) => ({ name, text: t });
const on = (name, handler) => ({ name, handler });
const set = (...vals) => ({ op: 'set', vals });
const def = (i) => ({ op: 'define', def: i });
const fire = (el, type) => ({ op: 'fire', el, type });
const KINDS = ['s:a', 'o:1', 'o:2', 'f:1', 'n', 'i:5', 'u', 'b:false', 'a:1:1,2', 's:'];

const PAGES = {
	// every way to have a setter, and every type of value
	setters: {
		spec: ['ce.data.setter', 'ce.data.case', 'ce.data.update'],
		vals: ['u'],
		defs: [{ name: '$a', own: [['own', []]], layers: [[['fooBar', []], ['foobar2', []]], [['inh', []]]] }],
		before: [0],
		els: [{ name: '$a', items: [sig('fooBar', 0), text('foobar2', 'x'), sig('inh', 0), sig('own', 0)] }],
		steps: KINDS.map((k) => set(k))
	},
	// names that differ from a setter in case only, a getter, a method and names of Element.prototype
	'no-setter': {
		spec: ['ce.data.defined-no-setter', 'ce.data.case', 'ce.data.update'],
		vals: ['u'],
		defs: [{ name: '$a', observed: ['foobar', 'ro'], layers: [[['fooBar', []], ['ro', null], ['m'], ['innerHTML', []]]] }],
		before: [0],
		els: [{ name: '$a', items: [sig('foobar', 0), sig('ro', 0), text('m'), sig('innerHTML', 0), sig('id', 0), text('Lit', 'Y')] }],
		steps: KINDS.map((k) => set(k))
	},
	undefined: {
		spec: ['ce.data.undefined-object', 'ce.data.undefined-primitive', 'ce.data.update'],
		vals: ['u'],
		defs: [],
		before: [],
		els: [{ name: '$a', items: [sig('fooBar', 0), text('lit'), lit('obj', 'o:1'), lit('num', 'i:1'), lit('nul', 'n')] }],
		steps: KINDS.map((k) => set(k))
	},
	// an object before the definition stays an own property, which hides the setter
	'define-later': {
		spec: ['ce.data.setter', 'ce.data.undefined-object', 'ce.data.undefined-primitive', 'ce.data.defined-no-setter'],
		vals: ['s:a', 'o:1'],
		defs: [{ name: '$a', layers: [[['foo', []], ['bar', []]]] }],
		before: [],
		els: [{ name: '$a', items: [sig('foo', 0), sig('bar', 1), sig('baz', 1)] }],
		steps: [set('s:b', 'o:2'), def(0), set('o:1', 'o:1'), set('n', 's:c'), set('s:d', 'n')]
	},
	is: {
		spec: ['ce.data.is-attribute', 'ce.data.setter', 'ce.data.undefined-object', 'ce.data.undefined-primitive'],
		vals: ['o:1'],
		defs: [
			{ name: '$b', extends: 'button', layers: [[['labEl', []]]] },
			{ name: '$c', extends: 'div', layers: [[['labEl', []]]] },
			{ name: '$d', layers: [[['labEl', []]]] }
		],
		before: [0, 2],
		els: [
			{ name: 'button', is: '$b', items: [sig('labEl', 0), sig('other', 0)] },
			{ name: 'div', is: '$c', items: [sig('labEl', 0), sig('other', 0)] },
			{ name: 'div', is: 'plain', items: [sig('labEl', 0)] },
			{ name: '$d', is: '', items: [sig('labEl', 0), sig('other', 0)] }
		],
		steps: [set('s:a'), def(1), set('s:b'), set('f:1'), set('n')]
	},
	// an `is` attribute with an expression: the key of a call is the value that it has then, so an attribute before
	// it in the source gets the old one; an element that is not defined, and a key that becomes defined
	'is-expression': {
		dyn: true,
		spec: ['ce.data.is-attribute', 'ce.data.undefined-object', 'ce.data.defined-no-setter'],
		vals: ['u', 'o:1'],
		defs: [{ name: '$b', extends: 'button', layers: [[['foo', []]]] }],
		before: [],
		els: [{ name: '$u', items: [sig('foo', 1), sig('is', 0), sig('bar', 1)] }],
		steps: [set('s:$b', 's:a'), set('s:$b', 'o:1'), def(0), set('s:$b', 'o:2'), set('s:$none', 'a:1:1,2'), set('s:$none', 'o:1'), set('s:$b', 'f:1'), set('n', 'o:2')]
	},
	// the key is `is` and not the name: a defined element with an `is` that is not registered, and back
	'is-expression-defined': {
		dyn: true,
		spec: ['ce.data.is-attribute', 'ce.data.setter', 'ce.data.undefined-primitive'],
		vals: ['s:$none', 's:a'],
		defs: [{ name: '$a', layers: [[['foo', []]]] }],
		before: [0],
		els: [{ name: '$a', items: [sig('is', 0), sig('foo', 1), sig('bar', 1)] }],
		steps: [set('s:$none', 'o:1'), set('s:$none', 'i:5'), set('n', 's:b'), set('n', 'o:2'), set('s:$other', 'n'), set('s:$other', 'b:true'), set('u', 'f:1'), set('s:', 'o:1'), set('s:$none', 'o:2'), set('s:', 's:c')]
	},
	// a built-in element, which does not become a customized one
	'is-expression-built-in': {
		dyn: true,
		spec: ['ce.data.is-attribute', 'ce.data.undefined-object', 'ce.data.defined-no-setter'],
		vals: ['s:$b', 'o:1'],
		defs: [{ name: '$b', extends: 'button', layers: [[['foo', []]]] }],
		before: [0],
		els: [{ name: 'button', items: [sig('is', 0), sig('foo', 1), text('lit')] }],
		steps: [set('s:$b', 's:a'), set('s:$none', 'o:2'), set('s:$none', 's:b'), set('s:$b', 'a:1:1,2')]
	},
	// $effect.tracking() in the setter and in the expression, and state that only the setter reads
	untracked: {
		spec: ['ce.data.untracked', 'ce.data.update'],
		vals: ['i:1', 's:p'],
		defs: [{ name: '$a', layers: [[['foo', ['tracking', 1]], ['trk', ['tracking']]]] }],
		before: [0],
		els: [{ name: '$a', items: [sig('foo', 0), { name: 'trk', expr: { tracking: true } }, sig('bar', 1)] }],
		steps: [set('i:1', 's:q'), set('i:2', 's:q'), set('i:2', 's:r'), set('i:3', 's:t')]
	},
	// a setter with the name of an event attribute, of the class and of HTMLElement.prototype
	events: {
		spec: ['ce.data.event-attribute', 'ce.data.is-attribute', 'ce.data.setter'],
		vals: ['o:1'],
		defs: [
			{ name: '$a', layers: [[['onfoo', []], ['ONfoo', []], ['onclick', []]]] },
			{ name: '$b', extends: 'button', layers: [[['onfoo', []]]] }
		],
		before: [0, 1],
		els: [
			{ name: '$a', items: [on('onfoo', 'A'), on('onclick', 'B'), sig('ONfoo', 0)] },
			{ name: 'button', is: '$b', items: [on('onfoo', 'C')] },
			{ name: '$u', items: [on('onfoo', 'D'), on('onclick', 'E')] }
		],
		steps: [fire(0, 'foo'), fire(0, 'click'), set('o:2'), fire(1, 'foo'), fire(2, 'foo'), fire(2, 'click')]
	},
	// an effect runs again only for its own state, and only when a derived has a new value
	update: {
		spec: ['ce.data.update', 'ce.data.setter', 'ce.data.defined-no-setter'],
		vals: ['i:1', 's:a'],
		ders: [0],
		defs: [{ name: '$a', observed: ['bar', 'baz'], layers: [[['foo', []], ['der', []], ['txt', []]]] }],
		before: [0],
		els: [{ name: '$a', items: [{ name: 'der', expr: { der: 0 } }, sig('foo', 1), sig('bar', 0), { name: 'txt', expr: { cat: ['a', 0, '-', 1] } }, { name: 'baz', expr: { der: 0 } }] }],
		steps: [set('i:3', 's:a'), set('i:4', 's:a'), set('i:4', 's:b'), set('i:4', 's:b'), set('i:5', 'n')]
	}
};

const VALS = ['u', 'n', 'b:true', 'b:false', 'i:0', 'i:7', 's:', 's:a', 's:b', 'o:1', 'o:2', 'a:1:1,2', 'f:1', 'f:2'];
const NAMES = ['foo', 'fooBar', 'Bar', 'data-x', 'onfoo', 'ONbar', 'baz'];

function randomPage(r) {
	const members = () =>
		NAMES.filter((n) => !n.includes('-') && r.chance(0.4)).map((n) => (r.chance(0.12) ? [n, null] : r.chance(0.12) ? [n] : [n, r.pick([[], [], ['tracking'], [1], ['tracking', 0]])]));
	// a getter would hide a setter below it, but a property assigned before the definition would hit it
	const layers = () => {
		const l = [members()];
		if (r.chance(0.5)) l.push(members().filter((m) => !l[0].some((x) => x[0] === m[0])));
		return l;
	};
	const before = [];
	const later = [];
	const defs = [];
	const names = ['$a', '$b', '$c'];
	for (const [i, name] of names.entries()) {
		if (i === 2 && r.chance(0.5)) continue; // never defined
		const early = r.chance(0.6);
		const d = { name, layers: layers() };
		if (i === 1) d.extends = 'button';
		if (early) d.observed = ['foo', 'foobar', 'baz'];
		(early ? before : later).push(defs.length);
		defs.push(d);
	}
	const vals = [r.pick(VALS), r.pick(VALS)];
	const cats = new Set();
	const els = names.slice(0, r.int(2, 3)).map((name, i) => {
		const seen = new Set();
		const items = [];
		for (let k = r.int(2, 4); k > 0; k--) {
			const n = r.pick(NAMES);
			// attributes that differ in case only write the same content attribute (Alone in the model)
			if (seen.has(n.toLowerCase())) continue;
			seen.add(n.toLowerCase());
			if (n.startsWith('on')) items.push(on(n, 'h' + i));
			else if (r.chance(0.15)) items.push(text(n, r.pick([null, 'x'])));
			else if (r.chance(0.2)) {
				const v = r.int(0, 1);
				cats.add(v);
				items.push({ name: n, expr: { cat: ['p', v] } });
			} else items.push(sig(n, r.int(0, 1)));
		}
		return i === 1 ? { name: 'button', is: name, items } : { name, items };
	});
	const steps = [];
	let cur = vals;
	for (let k = 0; k < 6; k++) {
		if (later.length && r.chance(0.4)) steps.push(def(later.shift()));
		cur = cur.map((c, i) => {
			const v = r.pick(VALS);
			return cats.has(i) && textOf(v) === textOf(c) ? c : v;
		});
		steps.push(set(...cur));
	}
	for (const [i, e] of els.entries()) if (e.items.some((x) => x.handler)) steps.push(fire(i, 'foo'));
	return { vals, defs, before, els, steps };
}

/** The requirements that a random page exercises. */
function pageReqs(sc) {
	const reqs = new Set(['ce.data.update']);
	for (const e of sc.els) {
		const d = sc.defs.findIndex((d) => d.name === (e.is ?? e.name));
		if (e.is) reqs.add('ce.data.is-attribute');
		if (e.items.some((i) => i.handler)) reqs.add('ce.data.event-attribute');
		const data = e.items.filter((i) => !i.handler);
		const setters = d < 0 ? [] : sc.defs[d].layers.flat().filter((m) => Array.isArray(m[1]));
		const hits = data.filter((i) => setters.some((m) => m[0] === i.name));
		if (d >= 0 && hits.length) {
			reqs.add('ce.data.setter');
			if (hits.some((i) => /[A-Z]/.test(i.name))) reqs.add('ce.data.case');
			if (hits.some((i) => setters.find((m) => m[0] === i.name)[1].length)) reqs.add('ce.data.untracked');
		}
		if (d >= 0 && data.length > hits.length) reqs.add('ce.data.defined-no-setter');
		if (!sc.before.includes(d) && data.length) reqs.add('ce.data.undefined-primitive').add('ce.data.undefined-object');
	}
	return [...reqs].sort();
}

// ---- Mode `spread` ----

/** @returns {Record<string, string>} */
function spreadFiles(id, sc) {
	const name = 'x-f1907' + id.replace(/[^a-z0-9]/g, '') + '-s';
	const t = sc.button ? { name: 'button', is: name } : { name };
	const d = sc.def && { ...sc.def, name, ...(sc.button && { extends: 'button' }) };
	const at = sc.at ?? 0;
	const out = run({ mode: 'spread', ...t, items: [], ...(d && { def: d, at }), steps: sc.steps });
	const expected = out.map((o) => [o.log, { ...Object.fromEntries(o.attrs), ...(t.is && { is: name }) }]);
	const obj = (s) => `{ ${s.map(([k, v]) => `${JSON.stringify(k)}: ${jsOf(v)}`).join(', ')} }`;
	const files = {};
	files['main.svelte'] = `<script module>
${VALUES}${d ? `\tconst define = () => ${defineJs(d)};\n` : ''}${d && at === 0 ? '\tdefine();\n' : ''}</script>

<script>
	let props = $state.raw(${obj(sc.steps[0])});
	export const steps = [
${sc.steps
	.slice(1)
	.map((s, i) => `\t\t() => { ${d && at === i + 1 ? 'define(); ' : ''}props = ${obj(s)}; },\n`)
	.join('')}	];
</script>

<${t.name}${t.is ? ` is="${t.is}"` : ''} {...props}></${t.name}>
`;
	files['test.js'] = `${testHead(['ce.data.spread', ...(t.is ? ['ce.data.is-attribute'] : [])], `A spread attribute on a custom element follows the model (generated from the Lean model, scenario ${id}`)}	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the values that the setters received, and the attributes
		const expected = [
${expected.map((e) => '\t\t\t' + JSON.stringify(e)).join(',\n')}
		];
		const el = target.firstElementChild;
		const state = () => [logs.splice(0), Object.fromEntries([...el.attributes].map((a) => [a.name, a.value]))];
		assert.deepEqual(state(), expected[0], 'after the mount');
		for (const [i, step] of instance.steps.entries()) {
			step();
			flushSync();
			assert.deepEqual(state(), expected[i + 1], 'after step ' + i);
		}
	}
});
`;
	return files;
}

const both = (...vs) => vs.map((v) => (v === null ? [] : [['foo', v], ['bar', v]]));
const SPREADS = {
	// `foo` has a setter and `bar` has none; a missing key is null
	'spread-defined': { def: { layers: [[['foo', []]]] }, steps: both('u', 's:a', 'o:1', 'o:1', 'f:1', 'f:2', null, 'i:5', 'u', 'b:false', 'n', 'a:1:1,2') },
	'spread-undefined': { steps: both('o:1', 's:a', 'f:1', 's:b', null, 'f:1', 'o:2', 'n', 'b:true', 'u', 'b:false') },
	'spread-define-later': { def: { layers: [[['foo', []]]] }, at: 2, steps: both('o:1', 's:a', 'o:2', 'f:1', 's:b', null) },
	'spread-is': { button: true, def: { layers: [[], [['foo', []]]] }, steps: [...both('o:1', 'f:1', 'i:3'), [['foo', 'o:2']], ...both('a:1:1,2')] }
};

function randomSpread(r) {
	const names = ['foo', 'bar', 'data-y', 'baz'];
	const l = () => ['foo', 'bar', 'baz'].filter(() => r.chance(0.4)).map((n) => [n, []]);
	const steps = [];
	for (let k = 0; k < 7; k++) steps.push(names.filter(() => r.chance(0.7)).map((n) => [n, r.pick(VALS)]));
	return { def: { layers: [l(), l()] }, at: r.pick([0, 0, 3]), steps };
}

/** Whether the specification determines what happens for the keys that disappear from a spread. */
function removalsOk(sc) {
	const setters = new Set(sc.def.layers.flat().map((m) => m[0]));
	/** @type {Map<string, string>} */
	const values = new Map();
	const set = new Set();
	for (const s of sc.steps) {
		const next = new Map(s);
		const gone = [...values.keys()].filter((k) => !next.has(k) && setters.has(k) && values.get(k) !== 'n');
		if (gone.length > 1 || gone.some((k) => !set.has(k))) return false;
		for (const k of values.keys()) if (!next.has(k)) values.set(k, 'n');
		for (const [k, v] of s) {
			values.set(k, v);
			if (v !== 'u') set.add(k);
		}
	}
	return true;
}

/** @type {Map<string, string>} */
const wanted = new Map();
let count = 0;
const add = (id, files) => {
	for (const [f, content] of Object.entries(files)) wanted.set(path.join(id, f), content);
	count++;
};
for (const [id, sc] of Object.entries(PAGES)) add(id, pageFiles(id, sc));
for (const [id, sc] of Object.entries(SPREADS)) add(id, spreadFiles(id, sc));
for (let i = 0; i < RANDOM_PAGES; i++) {
	const sc = randomPage(rngOf((i + 1) * 7919));
	const id = 'page-' + String(i).padStart(2, '0');
	add(id, pageFiles(id, { ...sc, spec: pageReqs(sc) }));
}
for (let i = 0, seed = 1; i < RANDOM_SPREADS; seed++) {
	const sc = randomSpread(rngOf(seed * 104729));
	if (!removalsOk(sc)) continue;
	const id = 'spread-' + String(i++).padStart(2, '0');
	add(id, spreadFiles(id, sc));
}

/** @param {string} dir @returns {string[]} */
const list = (dir) =>
	fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(dir, path.join(e.parentPath, e.name))) : [];

if (check) {
	const stale = [
		...[...wanted].filter(([f, content]) => !fs.existsSync(path.join(outDir, f)) || fs.readFileSync(path.join(outDir, f), 'utf8') !== content).map(([f]) => f),
		...list(outDir).filter((f) => !wanted.has(f))
	];
	if (stale.length) {
		console.error(`${path.relative(root, outDir)}: ${stale.length} files are not up to date:\n  ` + stale.join('\n  '));
		process.exit(1);
	}
	console.log(`${path.relative(root, outDir)}: up to date (${count} tests)`);
} else {
	fs.rmSync(outDir, { recursive: true, force: true });
	for (const [f, content] of wanted) {
		fs.mkdirSync(path.dirname(path.join(outDir, f)), { recursive: true });
		fs.writeFileSync(path.join(outDir, f), content);
	}
	console.log(`${path.relative(root, outDir)}: ${count} tests`);
}
