#!/usr/bin/env node
/**
 * Generator of conformance tests from the Lean model of styling (Annex D.8,
 * spec/93-annex-d-formal/08-style.md).
 *
 *   node tools/gen-lean-style-tests.js [--count N] [--seed S] [--out DIR] [--model "CMD ..."] [--check]
 *
 * It enumerates small components in the subset that the Lean model `SvelteStyle` formalizes: a
 * template of regular elements, `svelte:element`, if, each and key blocks and a component that
 * renders its children, with static, dynamic (`class={c ? 'a' : 'b'}`) and boolean attributes and
 * `class:` directives; and a style sheet of rules whose selectors use type, class, id and attribute
 * selectors, the four combinators, `:global(...)`, a bare `:global` inside a complex selector,
 * `:is`, `:where`, `:not`, `:has` and nested rules. Each rule has one declaration of its own
 * non-inherited property.
 *
 * For each component it asks the model (`svelte-model css`, one batch) for the number of
 * `css_unused_selector` warnings, the elements that bear the scope, and for every element of the
 * rendered DOM the properties that the effective rules give it, and writes a test into
 * tests/suite/90-formal-style/<name>/ that mounts the component and checks, for every element of
 * the target in document order, which of the properties apply (computed styles) and whether the
 * element bears the scope (a `.probe` rule of the component applies when the class `probe` is
 * added to it). Neither the scope class name nor the CSS text is asserted.
 *
 * Everything is deterministic for a given seed. `--model` defaults to
 * formal/lean/.lake/build/bin/svelte-model (run from formal/lean). `--check` generates into a
 * temporary directory and compares with the existing tests instead of writing them.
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
		count: { type: 'string', default: '16' },
		seed: { type: 'string', default: '1' },
		out: { type: 'string', default: path.join(ROOT, 'tests', 'suite', '90-formal-style') },
		model: { type: 'string', default: path.join(LEAN, '.lake', 'build', 'bin', 'svelte-model') },
		check: { type: 'boolean', default: false }
	}
});

const PER_FAMILY = Number(args.count);

// ---------------------------------------------------------------------------------------------
// Deterministic random numbers (mulberry32)

let seed = Number(args.seed) >>> 0;
function rand() {
	seed = (seed + 0x6d2b79f5) >>> 0;
	let t = seed;
	t = Math.imul(t ^ (t >>> 15), t | 1);
	t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
	return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
const pick = (xs) => xs[Math.floor(rand() * xs.length)];
const chance = (p) => rand() < p;
const int = (a, b) => a + Math.floor(rand() * (b - a + 1));

// ---------------------------------------------------------------------------------------------
// Templates
//
// Nodes: { t: 'el', tag, attrs, kids } | { t: 'dyn', tag, attrs, kids } (svelte:element)
//      | { t: 'if', cons, alt, show } | { t: 'each', body, alt, count } | { t: 'key', body }
//      | { t: 'comp', kids } | { t: 'text' }
// Attributes: { t: 'text', name, value } | { t: 'bool', name } | { t: 'cond', name, a, b, which }
//      | { t: 'dir', name, on }

const TAGS = ['div', 'p', 'span', 'em', 'b', 'section'];
const CLASSES = ['a', 'b', 'c'];
const PROBE = 'outline-style';
const PROPS = [
	['border-top-style', 'dotted'],
	['border-right-style', 'dotted'],
	['border-bottom-style', 'dotted'],
	['border-left-style', 'dotted'],
	['float', 'left'],
	['clear', 'both'],
	['text-decoration-line', 'underline'],
	['vertical-align', 'top'],
	['column-rule-style', 'dotted'],
	['table-layout', 'fixed']
];

let nextId;
function el(tag, attrs, kids) {
	return { t: 'el', tag, attrs, kids };
}

function randAttrs(opts) {
	const attrs = [];
	if (chance(0.55)) {
		if (opts.dynamic && chance(0.4)) {
			const a = pick(CLASSES);
			const b = pick(CLASSES.filter((x) => x !== a));
			attrs.push({ t: 'cond', name: 'class', a, b, which: chance(0.5) });
		} else {
			const n = int(1, 2);
			const cs = [...new Set(Array.from({ length: n }, () => pick(CLASSES)))];
			attrs.push({ t: 'text', name: 'class', value: cs.join(' ') });
		}
	}
	if (opts.dynamic && chance(0.25)) attrs.push({ t: 'dir', name: pick(CLASSES), on: chance(0.5) });
	if (opts.attrs && chance(0.3)) attrs.push({ t: 'text', name: 'data-x', value: pick(['1', 'one two', 'v-1']) });
	if (opts.attrs && chance(0.15)) attrs.push({ t: 'bool', name: 'hidden' });
	if (chance(0.1)) attrs.push({ t: 'text', name: 'id', value: pick(['x', 'y']) });
	return attrs;
}

const PHRASING = ['span', 'em', 'b'];
const isPhrasingParent = (tag) => tag === 'p' || PHRASING.includes(tag);

function randNodes(depth, opts, n = int(1, 3), phrasing = false) {
	const out = [];
	for (let i = 0; i < n; i++) out.push(randNode(depth, opts, phrasing));
	return out;
}

/** A random node; inside a `p`, `span`, `em` or `b` element (`phrasing`), elements are `span`,
 *  `em` or `b`, so that the HTML parser keeps the structure of the template. */
function randNode(depth, opts, phrasing = false) {
	const tags = phrasing ? PHRASING : TAGS;
	const r = rand();
	if (depth > 0 && opts.blocks && r < 0.3) {
		const k = pick(opts.comp ? ['if', 'if', 'each', 'each', 'key', 'comp'] : ['if', 'if', 'each', 'each', 'key']);
		if (k === 'if')
			return { t: 'if', cons: randNodes(depth - 1, opts, int(1, 2), phrasing), alt: chance(0.5) ? randNodes(depth - 1, opts, int(1, 2), phrasing) : null, show: chance(0.6) };
		if (k === 'each')
			return { t: 'each', body: randNodes(depth - 1, opts, int(1, 2), phrasing), alt: chance(0.4) ? randNodes(depth - 1, opts, 1, phrasing) : null, count: pick([0, 1, 2]) };
		if (k === 'key') return { t: 'key', body: randNodes(depth - 1, opts, int(1, 2), phrasing) };
		return { t: 'comp', kids: randNodes(depth - 1, opts, int(1, 2), phrasing) };
	}
	const tag = pick(tags);
	if (opts.dyn && r < 0.4) return { t: 'dyn', tag, attrs: randAttrs(opts), kids: depth > 0 && chance(0.5) ? randNodes(depth - 1, opts, int(1, 2), isPhrasingParent(tag)) : [{ t: 'text' }] };
	const kids = depth > 0 && chance(0.6) ? randNodes(depth - 1, opts, int(1, 3), isPhrasingParent(tag)) : [{ t: 'text' }];
	return el(tag, randAttrs(opts), kids);
}

/** The JSON form of `SvelteStyle.Node` of a node (formal/lean/SvelteStyle/Template.lean). */
function nodeJson(n) {
	switch (n.t) {
		case 'el':
			return { el: { id: nextId++, tag: n.tag, attrs: n.attrs.map(attrJson), kids: n.kids.map(nodeJson) } };
		case 'dyn':
			return { dyn: { id: nextId++, rt: n.tag, attrs: n.attrs.map(attrJson), kids: n.kids.map(nodeJson) } };
		case 'if':
			return { cond: { frags: [n.cons.map(nodeJson), n.alt ? n.alt.map(nodeJson) : null], pick: n.show ? 0 : 1 } };
		case 'each':
			return { each: { body: n.body.map(nodeJson), alt: n.alt ? n.alt.map(nodeJson) : null, count: n.count } };
		case 'key':
			return { cond: { frags: [n.body.map(nodeJson)], pick: 0 } };
		case 'comp':
			return { comp: { kids: n.kids.map(nodeJson) } };
		case 'text':
			return 'text';
	}
}

function attrJson(a) {
	switch (a.t) {
		case 'text':
			return { attr: { name: a.name, v: { text: { s: a.value } } } };
		case 'bool':
			return { attr: { name: a.name, v: 'none' } };
		case 'cond':
			return {
				attr: {
					name: a.name,
					v: { chunks: { cs: [{ expr: { g: { cond: { a: { lit: { s: a.a } }, b: { lit: { s: a.b } } } }, rt: a.which ? a.a : a.b } }] } }
				}
			};
		case 'dir':
			return { classDir: { name: a.name, on: a.on } };
	}
}

function attrSrc(a) {
	switch (a.t) {
		case 'text':
			return ` ${a.name}="${a.value}"`;
		case 'bool':
			return ` ${a.name}`;
		case 'cond':
			return ` ${a.name}={${a.which ? 'on' : 'off'} ? '${a.a}' : '${a.b}'}`;
		case 'dir':
			return ` class:${a.name}={${a.on ? 'on' : 'off'}}`;
	}
}

function nodeSrc(n) {
	switch (n.t) {
		case 'el':
			return `<${n.tag}${n.attrs.map(attrSrc).join('')}>${n.kids.map(nodeSrc).join('')}</${n.tag}>`;
		case 'dyn':
			return `<svelte:element this={'${n.tag}'}${n.attrs.map(attrSrc).join('')}>${n.kids.map(nodeSrc).join('')}</svelte:element>`;
		case 'if':
			return `{#if ${n.show ? 'on' : 'off'}}${n.cons.map(nodeSrc).join('')}${n.alt ? `{:else}${n.alt.map(nodeSrc).join('')}` : ''}{/if}`;
		case 'each':
			return `{#each ${JSON.stringify(Array.from({ length: n.count }, (_, i) => i + 1))} as _}${n.body.map(nodeSrc).join('')}${n.alt ? `{:else}${n.alt.map(nodeSrc).join('')}` : ''}{/each}`;
		case 'key':
			return `{#key on}${n.body.map(nodeSrc).join('')}{/key}`;
		case 'comp':
			return `<Child>${n.kids.map(nodeSrc).join('')}</Child>`;
		case 'text':
			return 't';
	}
}

function walk(nodes, f) {
	for (const n of nodes) {
		f(n);
		for (const k of [n.kids, n.cons, n.alt, n.body]) if (k) walk(k, f);
	}
}

// ---------------------------------------------------------------------------------------------
// Selectors
//
// Simple: { t: 'type', name } | { t: 'cls', name } | { t: 'id', name } | { t: 'attr', name, m, val }
//       | { t: 'pc', name, args } | { t: 'nest' }
// Relative: { comb: null | 'desc' | 'child' | 'next' | 'sub', sels }; complex: rels; list: complexes

const COMB_TEXT = { desc: ' ', child: ' > ', next: ' + ', sub: ' ~ ' };
const MATCH_TEXT = { eq: '=', incl: '~=', dash: '|=', pre: '^=', suf: '$=', sub: '*=' };

function simpleText(s) {
	switch (s.t) {
		case 'type':
			return s.name;
		case 'cls':
			return '.' + s.name;
		case 'id':
			return '#' + s.name;
		case 'attr':
			return `[${s.name}${s.m ? MATCH_TEXT[s.m] + JSON.stringify(s.val) : ''}]`;
		case 'pc':
			return ':' + s.name + (s.args ? '(' + s.args.map(cxText).join(', ') + ')' : '');
		case 'nest':
			return '&';
	}
}
function cxText(rels) {
	return rels.map((r, i) => (r.comb ? (i === 0 ? COMB_TEXT[r.comb].trimStart() : COMB_TEXT[r.comb]) : i === 0 ? '' : ' ') + r.sels.map(simpleText).join('')).join('');
}

let nextSel;
function simpleJson(s) {
	switch (s.t) {
		case 'type':
			return { type: { name: s.name, ns: null } };
		case 'cls':
			return { cls: { name: s.name } };
		case 'id':
			return { id: { name: s.name } };
		case 'attr':
			return { attr: { name: s.name, m: s.m ?? null, val: s.m ? s.val : null, flags: '' } };
		case 'pc':
			return { pc: { name: s.name, args: s.args ? s.args.map(cxJson) : null } };
		case 'nest':
			return 'nest';
	}
}
function cxJson(rels) {
	return { id: nextSel++, rels: rels.map((r) => ({ id: nextSel++, comb: r.comb, sels: r.sels.map(simpleJson) })) };
}

function randCompound(opts) {
	const sels = [];
	const r = rand();
	if (r < 0.45) sels.push({ t: 'type', name: pick(TAGS) });
	else if (r < 0.5) sels.push({ t: 'type', name: '*' });
	if (sels.length === 0 || chance(0.4)) {
		const k = rand();
		if (opts.attrs && k < 0.3) {
			const m = pick([null, 'eq', 'incl', 'dash', 'pre', 'suf', 'sub']);
			sels.push({ t: 'attr', name: pick(['data-x', 'data-x', 'hidden']), m, val: pick(['1', 'one', 'two', 'v', 'v-1']) });
		} else if (k < 0.37) sels.push({ t: 'id', name: pick(['x', 'y']) });
		else sels.push({ t: 'cls', name: pick(CLASSES) });
	}
	return sels;
}

function randComplex(opts, n = int(1, opts.maxRels ?? 2)) {
	const rels = [];
	for (let i = 0; i < n; i++) {
		rels.push({ comb: i === 0 ? null : pick(opts.combs ?? ['desc', 'child']), sels: randCompound(opts) });
	}
	return rels;
}

// ---------------------------------------------------------------------------------------------
// Families

const FAMILIES = {
	compound: {
		reqs: ['css.analysis.type', 'css.analysis.class-static', 'css.analysis.id', 'css.analysis.attribute'],
		opts: { attrs: true, maxRels: 1 },
		depth: 1
	},
	descendant: {
		reqs: ['css.analysis.descendant', 'css.scope.descendant'],
		opts: { blocks: true, dyn: true, combs: ['desc', 'child'], maxRels: 3 },
		depth: 3
	},
	siblings: {
		reqs: ['css.analysis.sibling'],
		opts: { blocks: true, combs: ['next', 'sub'], maxRels: 2 },
		depth: 2
	},
	mixed: {
		reqs: ['css.analysis.sibling', 'css.analysis.descendant'],
		opts: { blocks: true, dyn: true, combs: ['desc', 'child', 'next', 'sub'], maxRels: 3 },
		depth: 3
	},
	dynamic: {
		reqs: ['css.analysis.class-dynamic', 'css.analysis.class-directive', 'css.scope.mark-stable'],
		opts: { dynamic: true, blocks: true, combs: ['desc', 'next'], maxRels: 2 },
		depth: 2
	},
	components: {
		reqs: ['css.analysis.descendant', 'css.scope.own-elements'],
		opts: { blocks: true, comp: true, combs: ['desc', 'child', 'next', 'sub'], maxRels: 2 },
		depth: 3
	},
	global: {
		reqs: ['css.global.fn', 'css.global.fn-compound', 'css.global.block-inline', 'css.unused.global'],
		opts: { blocks: true, combs: ['desc', 'child', 'next', 'sub'], maxRels: 2, global: true },
		depth: 2
	},
	pseudo: {
		reqs: ['css.analysis.is-where', 'css.analysis.not', 'css.analysis.has', 'css.unused.in-is'],
		opts: { blocks: true, combs: ['desc', 'child'], maxRels: 2, pseudo: true },
		depth: 2
	},
	nesting: {
		reqs: ['css.analysis.nesting', 'css.nesting.implicit', 'css.nesting.scope'],
		opts: { blocks: true, combs: ['desc', 'child', 'next'], maxRels: 2, nesting: true },
		depth: 2
	}
};

/** A random complex selector of a family; it may wrap parts in `:global(...)` or pseudo-classes. */
function familyComplex(fam) {
	const o = fam.opts;
	let rels = randComplex(o);
	if (o.global) {
		const k = int(0, 3);
		if (k === 0) rels = [{ comb: null, sels: [{ t: 'pc', name: 'global', args: [[{ comb: null, sels: [{ t: 'cls', name: pick(CLASSES) }] }]] }] }, ...rels.map((r, i) => (i === 0 ? { ...r, comb: pick(o.combs) } : r))];
		else if (k === 1) rels = [...rels, { comb: pick(['desc', 'child']), sels: [{ t: 'pc', name: 'global', args: [[{ comb: null, sels: [{ t: 'cls', name: pick(CLASSES) }] }]] }] }];
		else if (k === 2) rels = [...rels, { comb: 'desc', sels: [{ t: 'pc', name: 'global', args: null }] }, { comb: 'desc', sels: randCompound(o) }];
		else {
			const r = rels[rels.length - 1];
			r.sels = [...r.sels, { t: 'pc', name: 'global', args: [[{ comb: null, sels: [{ t: 'cls', name: pick(CLASSES) }] }]] }];
		}
	}
	if (o.pseudo) {
		const r = rels[rels.length - 1];
		const name = pick(['is', 'where', 'not', 'has']);
		const args = Array.from({ length: int(1, 2) }, () => randComplex({ ...o, maxRels: name === 'has' ? 1 : 2 }));
		if (name === 'has' && chance(0.3)) args[0][0].comb = 'child';
		r.sels = [...r.sels, { t: 'pc', name, args }];
	}
	return rels;
}

/** A random style sheet of a family: rules with one property each, and the probe rule. */
function familySheet(fam) {
	const rules = [];
	const nRules = int(1, 3);
	let p = 0;
	for (let i = 0; i < nRules; i++) {
		let list = Array.from({ length: chance(0.25) ? 2 : 1 }, () => familyComplex(fam));
		// a complex selector with a bare `:global` may not share its list with one without
		// (css.global-block.list-mixed)
		if (list.length > 1 && list.some((rels) => rels.some((r) => r.sels[0]?.t === 'pc' && r.sels[0].name === 'global' && !r.sels[0].args))) list = [list[0]];
		const rule = { list, prop: PROPS[p++], nested: [] };
		if (fam.opts.nesting) {
			const nn = int(1, 2);
			for (let j = 0; j < nn; j++) {
				let rels = randComplex(fam.opts, 1);
				const k = int(0, 2);
				if (k === 0) rels = [{ comb: null, sels: [{ t: 'nest' }, ...rels[0].sels.filter((s) => s.t !== 'type')] }];
				else if (k === 1) rels = [{ comb: null, sels: [{ t: 'nest' }] }, { comb: pick(['desc', 'child', 'next']), sels: rels[0].sels }];
				rule.nested.push({ list: [rels], prop: PROPS[p++] });
			}
		}
		rules.push(rule);
	}
	return rules;
}

function sheetJson(rules) {
	const ruleJson = (r) => ({
		rule: {
			sel: r.list.map(cxJson),
			block: [{ decl: { prop: r.prop[0], value: r.prop[1] } }, ...(r.nested ?? []).map(ruleJson)]
		}
	});
	return [...rules.map(ruleJson), { rule: { sel: [cxJson([{ comb: null, sels: [{ t: 'cls', name: 'probe' }] }])], block: [{ decl: { prop: PROBE, value: 'dotted' } }] } }];
}

function sheetText(rules) {
	const ruleText = (r, indent) =>
		`${indent}${r.list.map(cxText).join(', ')} {\n${indent}\t${r.prop[0]}: ${r.prop[1]};\n${(r.nested ?? []).map((n) => ruleText(n, indent + '\t')).join('')}${indent}}\n`;
	return rules.map((r) => ruleText(r, '\t')).join('') + `\t.probe {\n\t\t${PROBE}: dotted;\n\t}\n`;
}

function usedProps(rules) {
	const out = [];
	const visit = (r) => {
		out.push(r.prop);
		(r.nested ?? []).forEach(visit);
	};
	rules.forEach(visit);
	return out;
}

/** The features of a program, for the choice of the requirement a test cites. */
function features(tmpl, rules) {
	const f = new Set();
	const text = sheetText(rules);
	if (/[>~+]| [a-z.#*[]/.test(text.replace(/^\t+/gm, ''))) f.add('comb');
	if (/ [+~] /.test(text)) f.add('sibling');
	if (/ > | [a-z.#*[&]/.test(text)) f.add('descendant');
	if (text.includes(':global(')) f.add('global-fn');
	if (text.includes(':global ')) f.add('global-inline');
	for (const n of ['is', 'where', 'not', 'has']) if (text.includes(':' + n + '(')) f.add(n);
	if (text.includes('[')) f.add('attr');
	if (text.includes('#')) f.add('id');
	walk(tmpl, (n) => {
		if (n.t === 'if' || n.t === 'each' || n.t === 'key') f.add('block');
		if (n.t === 'comp') f.add('comp');
		if (n.t === 'dyn') f.add('dyn');
		for (const a of n.attrs ?? []) {
			if (a.t === 'cond') f.add('class-dynamic');
			if (a.t === 'dir') f.add('class-directive');
		}
	});
	return f;
}

function chooseReqs(famName, f, out) {
	const reqs = ['css.scope.mark'];
	if (out.warnings > 0) reqs.push('css.unused.warning', 'css.scope.unused');
	const c = {
		compound: () => [f.has('attr') && 'css.analysis.attribute', f.has('id') && 'css.analysis.id', 'css.analysis.type'],
		descendant: () => [f.has('descendant') && 'css.analysis.descendant', f.has('dyn') && 'css.analysis.type'],
		siblings: () => [f.has('sibling') && 'css.analysis.sibling'],
		mixed: () => [f.has('sibling') && 'css.analysis.sibling', f.has('descendant') && 'css.analysis.descendant'],
		dynamic: () => [f.has('class-dynamic') && 'css.analysis.class-dynamic', f.has('class-directive') && 'css.analysis.class-directive'],
		components: () => [f.has('comp') && 'css.scope.own-elements', f.has('descendant') && 'css.analysis.descendant'],
		global: () => [f.has('global-fn') && 'css.global.fn', f.has('global-inline') && 'css.global.block-inline'],
		pseudo: () => [(f.has('is') || f.has('where')) && 'css.analysis.is-where', f.has('not') && 'css.analysis.not', f.has('has') && 'css.analysis.has'],
		nesting: () => ['css.analysis.nesting', 'css.nesting.implicit']
	}[famName]();
	for (const r of c) if (r) reqs.push(r);
	return [...new Set(reqs)];
}

// ---------------------------------------------------------------------------------------------
// Output

function mainSrc(tmpl, rules) {
	const hasComp = (() => {
		let h = false;
		walk(tmpl, (n) => (h ||= n.t === 'comp'));
		return h;
	})();
	return (
		`<script>\n${hasComp ? "\timport Child from './Child.svelte';\n" : ''}\tlet on = $state(true);\n\tlet off = $state(false);\n</script>\n\n` +
		tmpl.map(nodeSrc).join('') +
		`<i class="probe"></i>\n\n<style>\n${sheetText(rules)}</style>\n`
	);
}

const CHILD = `<script>\n\tlet { children } = $props();\n</script>\n\n{@render children?.()}\n`;

function testSrc(name, famName, reqs, out, props) {
	const expected = out.applied.map((a) => ({ scoped: a.scoped, props: a.props }));
	return `// Generated by tools/gen-lean-style-tests.js from the Lean model of styling
// (formal/lean/SvelteStyle, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** For each element of the target in document order: whether it bears the scope, and the
 *  properties that the effective rules of the component give it (\`svelte-model css\`). */
const expected = ${JSON.stringify(expected)};
const PROPS = ${JSON.stringify(Object.fromEntries(props))};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`Selector analysis and scoping agree with the Lean model (family ${famName}): which elements bear the scope and which rules apply to them, observed with computed styles (client and hydrate only: server rendering has no computed styles)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	warnings: ${JSON.stringify(Array(out.warnings).fill('css_unused_selector'))},

	test({ target, assert, window }) {
		const els = [...target.querySelectorAll('*')];
		assert.equal(els.length, expected.length, 'number of elements');
		els.forEach((el, k) => {
			const cs = window.getComputedStyle(el);
			for (const [p, v] of Object.entries(PROPS)) {
				assert.equal(cs.getPropertyValue(p) === v, expected[k].props.includes(p), \`element \${k} (\${el.localName}): \${p}\`);
			}
			const probe = el.classList.contains('probe');
			el.classList.add('probe');
			const scoped = window.getComputedStyle(el).getPropertyValue('${PROBE}') === 'dotted';
			if (!probe) el.classList.remove('probe');
			assert.equal(scoped, expected[k].scoped, \`element \${k} (\${el.localName}): scope\`);
		});
	}
});
`;
}

function main() {
	const programs = [];
	for (const [famName, fam] of Object.entries(FAMILIES)) {
		let made = 0;
		let tries = 0;
		while (made < PER_FAMILY && tries < PER_FAMILY * 20) {
			tries++;
			const tmpl = randNodes(fam.depth, fam.opts, int(1, 3));
			const rules = familySheet(fam);
			nextId = 1;
			nextSel = 1;
			const template = [...tmpl.map(nodeJson), { el: { id: nextId++, tag: 'i', attrs: [{ attr: { name: 'class', v: { text: { s: 'probe' } } } }], kids: [] } }];
			const sheet = sheetJson(rules);
			programs.push({ famName, fam, tmpl, rules, input: { template, sheet }, name: `${famName}-${String(made).padStart(3, '0')}` });
			made++;
		}
	}
	const [cmd, ...cmdArgs] = args.model.split(' ');
	const raw = execFileSync(cmd, [...cmdArgs, 'css'], { cwd: LEAN, input: JSON.stringify(programs.map((p) => p.input)), maxBuffer: 1 << 28 }).toString();
	const outs = JSON.parse(raw);
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-style-')) : args.out;
	if (!args.check) {
		fs.rmSync(outDir, { recursive: true, force: true });
	}
	fs.mkdirSync(outDir, { recursive: true });
	programs.forEach((p, i) => {
		const out = outs[i];
		if (out.error) throw new Error(`${p.name}: ${out.error}`);
		const dir = path.join(outDir, p.name);
		fs.mkdirSync(dir, { recursive: true });
		fs.writeFileSync(path.join(dir, 'main.svelte'), mainSrc(p.tmpl, p.rules));
		let hasComp = false;
		walk(p.tmpl, (n) => (hasComp ||= n.t === 'comp'));
		if (hasComp) fs.writeFileSync(path.join(dir, 'Child.svelte'), CHILD);
		const reqs = chooseReqs(p.famName, features(p.tmpl, p.rules), out);
		fs.writeFileSync(path.join(dir, 'test.js'), testSrc(p.name, p.famName, reqs, out, usedProps(p.rules)));
	});
	if (args.check) {
		const diff = (a, b) => {
			const fa = fs.readdirSync(a, { recursive: true }).sort();
			const fb = fs.existsSync(b) ? fs.readdirSync(b, { recursive: true }).sort() : [];
			if (JSON.stringify(fa) !== JSON.stringify(fb)) return true;
			return fa.some((f) => fs.statSync(path.join(a, f)).isFile() && fs.readFileSync(path.join(a, f), 'utf8') !== fs.readFileSync(path.join(b, f), 'utf8'));
		};
		if (diff(outDir, args.out)) {
			console.error('tests/suite/90-formal-style is out of date: run node tools/gen-lean-style-tests.js');
			process.exit(1);
		}
		console.log('up to date');
	} else {
		console.log(`wrote ${programs.length} tests to ${path.relative(ROOT, outDir)}`);
	}
}

main();
