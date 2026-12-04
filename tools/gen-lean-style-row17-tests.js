#!/usr/bin/env node
/**
 * Generator of conformance tests from the Lean model of the selector analysis for complex selectors
 * made of `:root` and one compound selector, and for nested rules (Annex D.8,
 * spec/93-annex-d-formal/08-style.md; formal/lean/SvelteStyle/R17RootLead.lean, R17Sheet.lean,
 * R17Nest.lean and R17NestLead.lean, row 17 of sec-annex-d-coverage).
 *
 *   node tools/gen-lean-style-row17-tests.js [--count N] [--seed S] [--out DIR] [--model "CMD ..."] [--check]
 *
 * Four families, each with a template of elements, blocks and legacy child components to which
 * elements are passed with `slot="x"` (the layouts of `90-formal-style-named`, or no component). Every
 * style sheet has one or two rules of the family followed by the rule `.probe`, whose outline marks the
 * elements that bear the scope.
 *
 * - `pair-NNN`: every complex selector is `:root X`, `:root > X`, `:root + X` or `:root ~ X` with one
 *   compound `X` (a type or class selector).
 * - `trail-NNN`: every complex selector is `X :root`, `X > :root`, `X + :root` or `X ~ :root`.
 *
 *   For these two families `prune_rootSheet_marks` (R17Sheet.lean) proves the marks of the analysis
 *   exactly, for the whole style sheet with `.probe`: each rule is decided as in a style sheet of its
 *   own (`prune_rootPair_marks`, `prune_rootTrail_marks`, `prune_flatOne_marks`). `:root <cb> X` is
 *   kept iff some element might match `X` and, unless the combinator is the descendant combinator,
 *   has no element parent (step 3.d and step 4.d of sec-applycombinator); `X <cb> :root` is kept iff
 *   some element might match `X` (step 1 of Truncate, sec-matchingselectors); the scoped elements are
 *   exactly the elements for which some rule holds, and `:root` is never scoped. The generator
 *   computes these marks independently here and checks the used selectors, the scoped elements and
 *   the scoped relative selectors of the model against them.
 *
 * - `nest-NNN`: every rule is `X { Y { ... } }` with compounds `X` and `Y` and no `&`, which CSS Nesting
 *   reads as `:is(X) Y` (css.nesting.implicit). `prune_sound_nest_named` (R17Nest.lean) proves that the
 *   analysis keeps `Y` whenever an element instance matched by `X` has a descendant element instance
 *   matched by `Y` in the render; the generator checks that implication on the model's marks.
 * - `lead-NNN`: every rule is `X { > Y { ... } }`, `X { + Y { ... } }` or `X { ~ Y { ... } }`, a nested
 *   rule that begins with a combinator (css.selector.leading-combinator), read as `:is(X) > Y` and so on.
 *   `prune_sound_nestLead_named` (R17NestLead.lean) proves that the analysis keeps `Y` whenever an
 *   element instance matched by `X` and one matched by `Y` are in that relation in the render, neither
 *   passed to a slot when the combinator is `+` or `~`; the generator checks that implication.
 *
 * In the test document `:root X` (descendant combinator) matches every element that matches `X`;
 * `:root > X`, `:root + X`, `:root ~ X` and `X <cb> :root` match none of its elements
 * (`matchesWith_root_sib`, `matchesWith_root_inner`; `:root > X` matches only children of the
 * document element, and the component is mounted below `body`). The expected values are the marks
 * of the analysis as specified (`usedP`, `scopedElementsP`, `warningsP` of `svelte-model css-slots`).
 * A program is written only when they equal those of `slotV` (from which `applied` is computed) and
 * when step 4.b as specified and before its correction agree (`css-named`), as in
 * `90-formal-style-root`.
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
const SUITE_DIR = path.join(ROOT, 'tests', 'suite', '90-formal-style-row17');

const { values: args } = parseArgs({
	options: {
		count: { type: 'string', default: '12' },
		seed: { type: 'string', default: '1719' },
		out: { type: 'string', default: SUITE_DIR },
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
// Nodes: { t: 'el', tag, cls, slot, kids } | { t: 'if', cons, alt, show } | { t: 'each', body, alt, count }
//      | { t: 'comp', kids } | { t: 'text' }

const TAGS = ['div', 'p', 'section', 'span', 'i'];
const CLASSES = ['a', 'c'];
const PROBE = 'outline-style';
const PROPS = [
	['border-top-style', 'dotted'],
	['border-right-style', 'dotted']
];

function randNodes(depth, n, inBlock) {
	const out = [];
	for (let i = 0; i < n; i++) out.push(randNode(depth, inBlock));
	return out;
}

function randNode(depth, inBlock) {
	const r = rand();
	if (depth > 0 && r < 0.4) {
		const kinds = ['if', 'each'];
		if (!inBlock) kinds.push('comp', 'comp', 'comp', 'comp');
		const k = pick(kinds);
		if (k === 'if')
			return { t: 'if', cons: randNodes(depth - 1, int(1, 2), true), alt: chance(0.5) ? randNodes(depth - 1, int(1, 2), true) : null, show: chance(0.6) };
		if (k === 'each')
			return { t: 'each', body: randNodes(depth - 1, int(1, 2), true), alt: chance(0.4) ? randNodes(depth - 1, 1, true) : null, count: pick([0, 1, 2, 2]) };
		const kids = randNodes(depth - 1, int(1, 3), true);
		kids.splice(int(0, kids.length), 0, { t: 'el', tag: pick(['b', 'i', 'p']), cls: chance(0.5) ? pick(CLASSES) : null, slot: 'x', kids: [{ t: 'text' }] });
		return { t: 'comp', kids };
	}
	if (r < 0.5) return { t: 'text' };
	const tag = pick(TAGS);
	const cls = chance(0.5) ? pick(CLASSES) : null;
	const container = tag === 'div' || tag === 'section';
	const kids = container && depth > 0 && chance(0.6) ? randNodes(depth - 1, int(1, 3), false) : [{ t: 'text' }];
	return { t: 'el', tag, cls, slot: null, kids };
}

let nextId;
let nestedIds;
const attrsJson = (n) => [
	...(n.cls ? [{ attr: { name: 'class', v: { text: { s: n.cls } } } }] : []),
	...(n.slot ? [{ attr: { name: 'slot', v: { text: { s: n.slot } } } }] : [])
];

/** The JSON form of `SvelteStyle.Node` (formal/lean/SvelteStyle/Template.lean). */
function nodeJson(n, nested = false) {
	const kid = (k) => nodeJson(k, nested);
	const inner = (k) => nodeJson(k, true);
	switch (n.t) {
		case 'el': {
			if (nested) nestedIds.add(nextId);
			n.id = nextId++;
			return { el: { id: n.id, tag: n.tag, attrs: attrsJson(n), kids: n.kids.map(kid) } };
		}
		case 'if':
			return { cond: { frags: [n.cons.map(inner), n.alt ? n.alt.map(inner) : null], pick: n.show ? 0 : 1 } };
		case 'each':
			return { each: { body: n.body.map(inner), alt: n.alt ? n.alt.map(inner) : null, count: n.count } };
		case 'comp':
			return { comp: { kids: n.kids.map(inner) } };
		case 'text':
			return 'text';
	}
}

function nodeSrc(n) {
	switch (n.t) {
		case 'el': {
			const a = `${n.cls ? ` class="${n.cls}"` : ''}${n.slot ? ` slot="${n.slot}"` : ''}`;
			return `<${n.tag}${a}>${n.kids.map(nodeSrc).join('')}</${n.tag}>`;
		}
		case 'if':
			return `{#if ${n.show ? 'on' : 'off'}}${n.cons.map(nodeSrc).join('')}${n.alt ? `{:else}${n.alt.map(nodeSrc).join('')}` : ''}{/if}`;
		case 'each':
			return `{#each ${JSON.stringify(Array.from({ length: n.count }, (_, i) => i + 1))} as _}${n.body.map(nodeSrc).join('')}${n.alt ? `{:else}${n.alt.map(nodeSrc).join('')}` : ''}{/each}`;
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

/** The concrete DOM (the model's `renderN`): nodes { tag, cls, inst, passed, kids }. */
function render(nodes, lay, inComp) {
	const out = [];
	for (const n of nodes) {
		if (n.t === 'el') {
			if (n.slot && inComp) continue;
			out.push({ tag: n.tag, cls: n.cls, inst: true, passed: false, kids: render(n.kids, lay, false) });
		} else if (n.t === 'if') out.push(...render(n.show ? n.cons : (n.alt ?? []), lay, false));
		else if (n.t === 'each') {
			if (n.count === 0) out.push(...render(n.alt ?? [], lay, false));
			else for (let i = 0; i < n.count; i++) out.push(...render(n.body, lay, false));
		} else if (n.t === 'comp') {
			const dk = render(n.kids, lay, true);
			const named = n.kids
				.filter((k) => k.t === 'el' && k.slot === 'x')
				.map((k) => ({ tag: k.tag, cls: k.cls, inst: true, passed: true, kids: render(k.kids, lay, false) }));
			const items = (is) => is.flatMap((it) => (it === 'dflt' ? dk : it.named ? named : it.wrap ? [{ tag: it.wrap.tag, inst: false, kids: items(it.wrap.kids) }] : []));
			out.push(...items(lay));
		}
	}
	return out;
}

/** The children lists of the DOM with at least two element instances. */
function domGroups(dom) {
	const groups = [];
	const go = (kids) => {
		groups.push(kids);
		for (const k of kids) go(k.kids);
	};
	go(dom);
	return groups.filter((g) => g.filter((x) => x.inst).length >= 2);
}

// ---------------------------------------------------------------------------------------------
// Selectors

const COMB_TEXT = { desc: ' ', child: ' > ', next: ' + ', sub: ' ~ ' };
const selText = (s) => (s.tag ? s.tag : '.' + s.cls);
const ROOT_JSON = [{ pc: { name: 'root', args: null } }];
const simpleJson = (s) => (s.tag ? { type: { name: s.tag, ns: null } } : { cls: { name: s.cls } });

function allInsts(dom) {
	const all = [];
	const collect = (ks, parent) => ks.forEach((k) => (k.inst && all.push({ k, parent }), collect(k.kids, k.inst ? k : parent)));
	collect(dom, null);
	return all;
}

function compoundOf(e) {
	if (e.cls === 'probe') return { tag: e.tag };
	return e.cls && chance(0.5) ? { cls: e.cls } : { tag: e.tag };
}
const randCompound = () => (chance(0.5) ? { tag: pick([...TAGS, 'b']) } : { cls: pick(CLASSES) });

/** `:root <cb> X`; the relative selectors are { comb, sel } with sel null for `:root`. */
function randPair(dom) {
	const all = allInsts(dom);
	const sel = all.length > 0 && chance(0.8) ? compoundOf(pick(all).k) : randCompound();
	return [{ comb: null, sel: null }, { comb: pick(['desc', 'child', 'next', 'sub']), sel }];
}

/** `X { Y { ... } }`: two compounds, mostly of element instances of the render. */
function randNest(dom) {
	const all = allInsts(dom);
	const nested = all.filter((x) => x.parent);
	if (nested.length > 0 && chance(0.6)) {
		const x = pick(nested);
		return { outer: compoundOf(x.parent), inner: compoundOf(x.k) };
	}
	const outer = all.length > 0 && chance(0.8) ? compoundOf(pick(all).k) : randCompound();
	const inner = all.length > 0 && chance(0.8) ? compoundOf(pick(all).k) : randCompound();
	return { outer, inner };
}

/** Whether some element instance matched by `X` has a descendant element instance matched by `Y`
 *  in the render (the hypothesis of `prune_sound_nest_named`, which then says that `Y` is kept). */
function nestMatches(dom, n) {
	const m = (s, k) => (s.tag ? s.tag === k.tag : k.cls === s.cls);
	const below = (ks) => ks.some((k) => (k.inst && m(n.inner, k)) || below(k.kids));
	const go = (ks) => ks.some((k) => (k.inst && m(n.outer, k) && below(k.kids)) || go(k.kids));
	return go(dom);
}

/** The rendered `<i class="probe">` after the component's markup (a sibling of its top-level elements). */
const PROBE_EL = { tag: 'i', cls: 'probe', inst: true, passed: false, kids: [] };

/** The pairs of element instances (a, b) of the render in the relation of the combinator `comb`:
 *  `b` a child of `a` (`child`), the next element sibling (`next`) or a later one (`sub`). */
function relPairs(dom, comb) {
	const out = [];
	const go = (kids) => {
		kids.forEach((a, i) => {
			if (!a.inst) return;
			if (comb === 'child') for (const b of a.kids) b.inst && out.push([a, b]);
			else if (comb === 'next') i + 1 < kids.length && kids[i + 1].inst && out.push([a, kids[i + 1]]);
			else for (const b of kids.slice(i + 1)) b.inst && out.push([a, b]);
		});
		for (const k of kids) go(k.kids);
	};
	go([...dom, PROBE_EL]);
	return out;
}

/** `X { <cb> Y { ... } }` with a leading combinator `>`, `+` or `~`: mostly compounds of a pair of
 *  element instances in that relation in the render. */
function randLead(dom) {
	const comb = pick(['child', 'next', 'sub']);
	const pairs = relPairs(dom, comb);
	if (pairs.length > 0 && chance(0.6)) {
		const [a, b] = pick(pairs);
		return { outer: compoundOf(a), inner: compoundOf(b), comb };
	}
	const all = allInsts(dom);
	const outer = all.length > 0 && chance(0.8) ? compoundOf(pick(all).k) : randCompound();
	const inner = all.length > 0 && chance(0.8) ? compoundOf(pick(all).k) : randCompound();
	return { outer, inner, comb };
}

/** Whether the hypothesis of `prune_sound_nestLead_named` holds: an element instance matched by `X`
 *  and one matched by `Y` in the relation of the combinator, neither passed to a slot when the
 *  combinator is `+` or `~` (`SideSib`), each matched by an element instance. */
function leadMatches(dom, n) {
	const m = (s, k) => (s.tag ? s.tag === k.tag : k.cls === s.cls);
	return relPairs(dom, n.comb).some(([a, b]) => m(n.outer, a) && m(n.inner, b) && (n.comb === 'child' || (!a.passed && !b.passed)));
}

/** `X <cb> :root`. */
function randTrail1(dom) {
	const all = allInsts(dom);
	const sel = all.length > 0 && chance(0.75) ? compoundOf(pick(all).k) : randCompound();
	return [{ comb: null, sel }, { comb: pick(['desc', 'child', 'next', 'sub']), sel: null }];
}

/** The elements of the template with whether they have an element parent (components and blocks
 *  are transparent, sec-css-analysis-template). */
function templateEls(nodes) {
	const out = [];
	const go = (ns, hasParent) => {
		for (const n of ns) {
			if (n.t === 'el') {
				out.push({ tag: n.tag, cls: n.cls, hasParent, id: n.id });
				go(n.kids, true);
			} else for (const k of [n.kids, n.cons, n.alt, n.body]) if (k) go(k, hasParent);
		}
	};
	go(nodes, false);
	return out;
}

/** `flatMight` of a type or class selector (formal/lean/SvelteStyle/R17RootLead.lean). */
const mightMatch = (s, e) => (s.tag ? s.tag === e.tag : e.cls === s.cls);

/** `RootForm.hit` (R17Sheet.lean): whether ApplySelector of the rule succeeds at the element `e`,
 *  for `:root <cb> X` (`pair`), `X <cb> :root` (`trail`) and `X` alone (`one`, the rule `.probe`). */
function hitByTheorem(fam, cx, e) {
	if (fam === 'pair') return mightMatch(cx[1].sel, e) && (cx[1].comb === 'desc' || !e.hasParent);
	return mightMatch(cx[0].sel, e);
}

/** The marks that `prune_rootSheet_marks` states for the whole style sheet (the rules and `.probe`):
 *  the used selectors, the scoped elements and the scoped relative selectors. The `.probe` element is
 *  a top-level element too. */
function sheetMarks(fam, rules, cxIds, els) {
	const forms = [...rules.map((r, j) => ({ fam, cx: r.cx, ...cxIds[j] })), { fam: 'one', cx: [{ comb: null, sel: { cls: 'probe' } }], ...cxIds[rules.length] }];
	const used = [];
	const scoped = new Set();
	const rels = [];
	for (const f of forms) {
		const hits = els.filter((e) => hitByTheorem(f.fam, f.cx, e));
		if (hits.length === 0) continue;
		used.push(f.id);
		rels.push(f.xRel);
		for (const e of hits) scoped.add(e.id);
	}
	return { used, scoped: [...scoped], rels };
}

const LEAD_TEXT = { child: '> ', next: '+ ', sub: '~ ' };
const nestText = (n) => `${selText(n.outer)} { ${n.comb ? LEAD_TEXT[n.comb] : ''}${selText(n.inner)} }`;
const cxText = (rels) => rels.map((r, i) => (i === 0 ? '' : COMB_TEXT[r.comb]) + (r.sel ? selText(r.sel) : ':root')).join('');

let nextSel;
const cxJson = (rels) => ({ id: nextSel++, rels: rels.map((r) => ({ id: nextSel++, comb: r.comb, sels: r.sel ? [simpleJson(r.sel)] : ROOT_JSON })) });

function sheetJson(rules) {
	return [
		...rules.map((r) =>
			r.nest
				? { rule: { sel: [cxJson([{ comb: null, sel: r.nest.outer }])], block: [{ rule: { sel: [cxJson([{ comb: r.nest.comb ?? null, sel: r.nest.inner }])], block: [{ decl: { prop: r.prop[0], value: r.prop[1] } }] } }] } }
				: { rule: { sel: [cxJson(r.cx)], block: [{ decl: { prop: r.prop[0], value: r.prop[1] } }] } }
		),
		{ rule: { sel: [cxJson([{ comb: null, sel: { cls: 'probe' } }])], block: [{ decl: { prop: PROBE, value: 'dotted' } }] } }
	];
}

function sheetText(rules) {
	return rules.map((r) => (r.nest ? `\t${selText(r.nest.outer)} {\n\t\t${r.nest.comb ? LEAD_TEXT[r.nest.comb] : ''}${selText(r.nest.inner)} {\n\t\t\t${r.prop[0]}: ${r.prop[1]};\n\t\t}\n\t}\n` : `\t${cxText(r.cx)} {\n\t\t${r.prop[0]}: ${r.prop[1]};\n\t}\n`)).join('') + `\t.probe {\n\t\t${PROBE}: dotted;\n\t}\n`;
}

// ---------------------------------------------------------------------------------------------
// Layouts of the child component

const LAYOUTS = {
	before: { layout: [{ named: { name: 'x' } }, 'dflt'], child: '<slot name="x" /><slot />\n', dflt: true },
	after: { layout: ['dflt', { named: { name: 'x' } }], child: '<slot /><slot name="x" />\n', dflt: true },
	top: { layout: [{ named: { name: 'x' } }], child: '<slot name="x" />\n', dflt: false },
	none: { layout: ['dflt'], child: null, dflt: false }
};

function chooseReqs(fam, lay, out, rules, hasComp) {
	const reqs =
		fam === 'nest'
			? ['css.syntax.nested-rules', 'css.nesting.implicit', 'css.analysis.descendant']
			: fam === 'lead'
				? ['css.syntax.nested-rules', 'css.selector.leading-combinator', 'css.nesting.implicit']
				: ['css.global.root'];
	if (fam === 'lead' && rules.some((r) => r.nest.comb === 'child')) reqs.push('css.analysis.descendant');
	if (fam === 'lead' && rules.some((r) => r.nest.comb !== 'child')) reqs.push('css.analysis.sibling');
	const combs = fam === 'pair' || fam === 'trail' ? rules.map((r) => r.cx[1].comb) : [];
	if (fam === 'pair' && combs.some((c) => c === 'next' || c === 'sub')) reqs.push('css.analysis.sibling');
	if (fam === 'pair' && combs.some((c) => c === 'desc' || c === 'child')) reqs.push('css.analysis.descendant');
	if (hasComp) {
		reqs.push('legacy.slot.attribute', 'legacy.slot.named');
		if (LAYOUTS[lay].dflt) reqs.push('legacy.slot.default');
	}
	reqs.push('css.scope.mark');
	if (out.warningsP > 0) reqs.push('css.unused.warning');
	return reqs;
}

// ---------------------------------------------------------------------------------------------
// Output

function mainSrc(tmpl, rules, hasComp) {
	return (
		`<script>\n${hasComp ? "\timport Child from './Child.svelte';\n" : ''}\tlet on = $state(true);\n\tlet off = $state(false);\n</script>\n\n` +
		tmpl.map(nodeSrc).join('') +
		`<i class="probe"></i>\n\n<style>\n${sheetText(rules)}</style>\n`
	);
}

const DESCRIPTIONS = {
	pair: 'Complex selectors :root X, :root > X, :root + X and :root ~ X with one compound X, in a style sheet of one or two such rules and .probe. In the test document :root X matches the elements that match X, and :root > X, :root + X and :root ~ X match none (the component is mounted below body). prune_rootSheet_marks (Annex D.8) proves for the whole style sheet that the analysis keeps such a selector iff some element might match X and, except with the descendant combinator, has no element parent (step 3.d and step 4.d of sec-applycombinator), and that the scoped elements are exactly the elements for which some rule holds',
	nest: 'Rules X { Y { ... } } with compounds X and Y and no nesting selector, read as :is(X) Y (css.nesting.implicit): prune_sound_nest_named (Annex D.8) proves that the analysis keeps Y whenever an element instance matched by X has a descendant element instance matched by Y (step 2 of sec-matchingselectors, step 1.i of sec-relativeselectormightapply)',
	lead: 'Nested rules X { > Y { ... } }, X { + Y { ... } } and X { ~ Y { ... } } that begin with a combinator (css.selector.leading-combinator), read as :is(X) > Y and so on (css.nesting.implicit): prune_sound_nestLead_named (Annex D.8) proves that the analysis keeps Y whenever an element instance matched by X and one matched by Y are in that relation, neither passed to a slot for + and ~ (step 2 of sec-matchingselectors, step 1.i of sec-relativeselectormightapply, sec-applycombinator)',
	trail: 'Complex selectors X :root, X > :root, X + :root and X ~ :root with one compound X, in a style sheet of one or two such rules and .probe: they match no element of any document, and prune_rootSheet_marks (Annex D.8) proves for the whole style sheet that the analysis keeps such a selector iff some element might match X, and that the scoped elements are exactly the elements for which some rule holds (step 1 of Truncate, sec-matchingselectors)'
};

function testSrc(fam, lay, reqs, out, props, kept) {
	const expected = out.applied.map((a) => ({ scoped: a.scoped, props: a.props }));
	return `// Generated by tools/gen-lean-style-row17-tests.js from the Lean model of the selector analysis
// for complex selectors made of :root and one compound selector and for nested rules
// (formal/lean/SvelteStyle/R17RootLead.lean, R17Sheet.lean, R17Nest.lean, R17NestLead.lean, Annex D.8).
// Do not edit: regenerate.
import { defineTest } from '#harness';

/** For each element below the target in document order (element instances of the component and
 *  elements of the child component): whether it bears the scope, and the properties that the
 *  effective rules of the component give it (\`svelte-model css-slots\`).${fam === 'nest' || fam === 'lead' ? '' : ` Only .probe and :root X (with the
 *  descendant combinator) can apply to an element of the test document: the component is mounted
 *  below body, so :root > X, :root + X, :root ~ X and X <cb> :root match none of its elements.`} */
const expected = ${JSON.stringify(expected)};
const PROPS = ${JSON.stringify(Object.fromEntries(props))};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`${DESCRIPTIONS[fam]}. Child layout: ${lay}; selectors kept by the analysis: ${kept}. The test checks which elements bear the scope and which rules apply (client and hydrate only: server rendering has no computed styles), and the css_unused_selector warnings`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	warnings: ${JSON.stringify(Array(out.warningsP).fill('css_unused_selector'))},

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
	for (const fam of ['pair', 'trail', 'nest', 'lead']) {
		for (let tries = 0; tries < PER_FAMILY * 20; tries++) {
			const lay = pick(Object.keys(LAYOUTS));
			let tmpl = randNodes(3, int(2, 4), false);
			let hasComp = false;
			walk(tmpl, (n) => (hasComp ||= n.t === 'comp'));
			if (lay === 'none' && hasComp) continue;
			if (lay !== 'none' && !hasComp) continue;
			const dom = render(tmpl, LAYOUTS[lay].layout, false);
			const rules = Array.from({ length: int(1, 2) }, (_, i) => (fam === 'nest' ? { nest: randNest(dom), prop: PROPS[i] } : fam === 'lead' ? { nest: randLead(dom), prop: PROPS[i] } : { cx: fam === 'pair' ? randPair(dom) : randTrail1(dom), prop: PROPS[i] }));
			nextId = 1;
			nextSel = 1;
			nestedIds = new Set();
			const probeId = nextId++;
			const template = [...tmpl.map((n) => nodeJson(n)), { el: { id: probeId, tag: 'i', attrs: [{ attr: { name: 'class', v: { text: { s: 'probe' } } } }], kids: [] } }];
			const sheet = sheetJson(rules);
			// the ids of each complex selector of the style sheet and of its relative selector X
			const cxIds = sheet.map((r) => ({ id: r.rule.sel[0].id, xRel: r.rule.sel[0].rels.find((q) => !q.sels.some((x) => x.pc && x.pc.name === 'root'))?.id }));
			programs.push({ fam, lay, tmpl, dom, rules, hasComp, cxIds, tels: [...templateEls(tmpl), { tag: 'i', cls: 'probe', hasParent: false, id: probeId }], ruleIds: sheet.slice(0, rules.length).map((r) => (rules.length && r.rule.block[0].rule ? r.rule.block[0].rule.sel[0].id : r.rule.sel[0].id)), input: { template, sheet, layout: LAYOUTS[lay].layout } });
		}
	}
	const [cmd, ...cmdArgs] = args.model.split(' ');
	const run = (sub) => JSON.parse(execFileSync(cmd, [...cmdArgs, sub], { cwd: LEAN, input: JSON.stringify(programs.map((p) => p.input)), maxBuffer: 1 << 28 }).toString());
	const outs = run('css-slots');
	const outsN = run('css-named');
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-style-row17-')) : args.out;
	if (!args.check) fs.rmSync(outDir, { recursive: true, force: true });
	fs.mkdirSync(outDir, { recursive: true });
	const made = {};
	const stat = { skippedSlotV: 0, skipped4b: 0, kept: 0, removed: 0 };
	const same = (a, b) => JSON.stringify([...a].sort()) === JSON.stringify([...b].sort());
	programs.forEach((p, i) => {
		const out = outs[i];
		const outN = outsN[i];
		if (out.error) throw new Error(`${p.fam}: ${out.error}`);
		// the hypotheses of documentN_rendersN (R17NamedExec.lean)
		if (out.renderOK !== true) throw new Error(`${p.fam}: renderOK is false`);
		if (out.errors && out.errors.length) return;
		// no rule other than .probe may apply: every selector matches no element (matchesWith_root_inner, matchesWith_root_sib)
		// only `.probe` and `:root X` (descendant combinator) can apply in the test document: the others
		// match no element of it (matchesWith_root_sib, matchesWith_root_inner, and `:root > X` only
		// children of the document element)
		const mayApply = new Set([PROBE, ...p.rules.filter((r) => p.fam === 'nest' || p.fam === 'lead' || (p.fam === 'pair' && r.cx[1].comb === 'desc')).map((r) => r.prop[0])]);
		if (out.applied.some((a) => a.props.some((q) => !mayApply.has(q)))) throw new Error(`${p.fam}: a :root selector applies to an element`);
		// for `pair` and `trail`, the marks that prune_rootSheet_marks states for the whole style sheet;
		// for `nest` and `lead`, the implications that prune_sound_nest_named and prune_sound_nestLead_named state
		p.rules.forEach((r, j) => {
			if (p.fam === 'nest' && nestMatches(p.dom, r.nest) && !out.usedP.includes(p.ruleIds[j])) throw new Error(`nest: ${nestText(r.nest)} is matched but removed`);
			if (p.fam === 'lead' && leadMatches(p.dom, r.nest) && !out.usedP.includes(p.ruleIds[j])) throw new Error(`lead: ${nestText(r.nest)} is matched but removed`);
		});
		if (p.fam === 'pair' || p.fam === 'trail') {
			const th = sheetMarks(p.fam, p.rules, p.cxIds, p.tels);
			if (!same(out.usedP, th.used) || !same(out.scopedElementsP, th.scoped) || !same(out.relsP, th.rels)) throw new Error(`${p.fam}: ${p.rules.map((r) => cxText(r.cx)).join(', ')} differs from prune_rootSheet_marks`);
		}
		if (!same(outN.used, outN.used0) || !same(outN.scopedElements, outN.scopedElements0) || !same(outN.rels, outN.rels0)) {
			stat.skipped4b++;
			return;
		}
		if (!(same(out.used, out.usedP) && same(out.scopedElements, out.scopedElementsP) && same(out.rels, out.relsP) && out.warnings === out.warningsP)) {
			stat.skippedSlotV++;
			return;
		}
		if ((made[p.fam] ?? 0) >= PER_FAMILY) return;
		// half of each family has a selector that the analysis removes
		if ((made[p.fam] ?? 0) < PER_FAMILY / 2 && p.ruleIds.every((id) => out.usedP.includes(id))) return;
		const kept = p.rules.map((r, j) => `${r.nest ? nestText(r.nest) : cxText(r.cx)} ${out.usedP.includes(p.ruleIds[j]) ? 'kept' : 'removed'}`).join(', ');
		p.ruleIds.forEach((id) => (out.usedP.includes(id) ? stat.kept++ : stat.removed++));
		const reqs = chooseReqs(p.fam, p.lay, out, p.rules, p.hasComp);
		const k = made[p.fam] ?? 0;
		made[p.fam] = k + 1;
		const dir = path.join(outDir, `${p.fam}-${String(k).padStart(3, '0')}`);
		fs.mkdirSync(dir, { recursive: true });
		fs.writeFileSync(path.join(dir, 'main.svelte'), mainSrc(p.tmpl, p.rules, p.hasComp));
		if (p.hasComp) fs.writeFileSync(path.join(dir, 'Child.svelte'), LAYOUTS[p.lay].child);
		fs.writeFileSync(path.join(dir, 'test.js'), testSrc(p.fam, p.lay, reqs, out, p.rules.map((r) => r.prop), kept));
	});
	if (args.check) {
		const diff = (a, b) => {
			const fa = fs.readdirSync(a, { recursive: true }).sort();
			const fb = fs.existsSync(b) ? fs.readdirSync(b, { recursive: true }).sort() : [];
			if (JSON.stringify(fa) !== JSON.stringify(fb)) return true;
			return fa.some((f) => fs.statSync(path.join(a, f)).isFile() && fs.readFileSync(path.join(a, f), 'utf8') !== fs.readFileSync(path.join(b, f), 'utf8'));
		};
		if (diff(outDir, args.out)) {
			console.error('tests/suite/90-formal-style-row17 is out of date: run node tools/gen-lean-style-row17-tests.js');
			process.exit(1);
		}
		console.log('up to date');
	} else {
		console.log(`wrote ${Object.values(made).reduce((a, b) => a + b, 0)} tests to ${path.relative(ROOT, outDir)} (${JSON.stringify(made)}); of ${programs.length} programs, ${stat.skippedSlotV} on which slotV and the specification differ and ${stat.skipped4b} on which step 4.b as specified and before its correction differ were skipped; selectors of the written tests: ${stat.kept} kept, ${stat.removed} removed`);
	}
}

main();
