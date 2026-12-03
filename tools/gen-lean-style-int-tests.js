#!/usr/bin/env node
/**
 * Generator of conformance tests from the Lean model of the selector analysis with `slot`
 * attributes, `{@html ...}` and the markup of components (Annex D.8,
 * spec/93-annex-d-formal/08-style.md; formal/lean/SvelteStyle/Integ*.lean).
 *
 *   node tools/gen-lean-style-int-tests.js [--count N] [--seed S] [--out DIR] [--model "CMD ..."] [--check]
 *
 * `prune_sound_integ` proves that PruneStyleSheet, with step 2.a.i of PossibleElementSiblings as
 * corrected for `slot` attributes (sec-possibleelementsiblings), keeps every selector of the
 * extended fragment that matches an element instance of a render of `RendI`: templates with
 * `slot` attributes, `{@html ...}` tags, and components that render their own markup around their
 * children, once. The tests exercise these templates:
 *
 * - `ce-NNN`: elements and blocks inside a custom element `<x-el>`, some with a `slot` attribute,
 *   which is an ordinary attribute there (legacy.slot-attr.early.placement): they are rendered in
 *   place and are siblings like any other element;
 * - `drop-NNN`: components whose last child is `<b slot="x">`, the child component being
 *   `<slot />` (legacy), so that the element is not rendered;
 * - `wrap-NNN`: the same with `<slot /><span><slot name="x" /></span>`, so that the element is
 *   rendered inside an element of the child component;
 * - `markup-NNN`: components whose child component renders `<b></b>{children}<b></b>` or
 *   `<div>{children}</div>`, and `{@html '<em></em>'}` tags, with sibling, descendant and child
 *   combinators.
 *
 * Each component has one or two rules with one declaration of its own non-inherited property, and a
 * `.probe` rule. The model (`svelte-model css-int`) gives the `css_unused_selector` warnings and,
 * for every element below the target in document order (element instances of the component and
 * the elements of the markup of the child component and of `{@html ...}`), whether it bears the
 * scope and which properties apply; the test mounts the component (client and hydrate) and checks
 * them with computed styles (`IntegExec.documentI_rendersI` proves that the document the model renders
 * below `main` is a render of `RendI`, so `prune_sound_integ` covers it). The model runs two versions of the analysis: `slotP` (with the change
 * of step 4.b proposed in Annex D.8: an element with a `slot` attribute in the children of a
 * component is probably there and does not end the scan of NestedSiblings) and `slot0` (step 4.b as
 * the specification states it); programs on which they differ (in the used selectors, the scoped
 * elements or the relative selectors marked for ScopeComplexSelector) are not written (their number is
 * printed), so every test follows the specification as it stands. The element with a `slot`
 * attribute is a `<b>` that no selector names: the search that starts from such an element is not
 * sound as the specification states it (`IntegExamples.slotTop_counter`) and is not tested here.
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
const SUITE_DIR = path.join(ROOT, 'tests', 'suite', '90-formal-style-int');

const { values: args } = parseArgs({
	options: {
		count: { type: 'string', default: '12' },
		seed: { type: 'string', default: '11' },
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
//      | { t: 'comp', kids } | { t: 'html' } | { t: 'text' }

const TAGS = ['div', 'p', 'section', 'span', 'i'];
const CLASSES = ['a', 'b'];
const PROBE = 'outline-style';
const PROPS = [
	['border-top-style', 'dotted'],
	['border-right-style', 'dotted'],
	['float', 'left']
];

/** A random fragment. `ctx.ce`: inside a custom element (slot attributes allowed);
 *  `ctx.comps`: components allowed (not directly inside a block or the children of a component,
 *  `inBlock`); `ctx.html`: `{@html ...}` tags allowed. */
function randNodes(depth, ctx, n, inBlock) {
	const out = [];
	for (let i = 0; i < n; i++) out.push(randNode(depth, ctx, inBlock));
	return out;
}

function randNode(depth, ctx, inBlock) {
	const r = rand();
	if (depth > 0 && r < 0.35) {
		const kinds = ['if', 'each'];
		if (ctx.comps && !inBlock) kinds.push('comp', 'comp', 'comp');
		if (ctx.ceRoot && !ctx.ce) kinds.push('ce', 'ce', 'ce');
		const k = pick(kinds);
		if (k === 'if')
			return { t: 'if', cons: randNodes(depth - 1, ctx, int(1, 2), true), alt: chance(0.5) ? randNodes(depth - 1, ctx, int(1, 2), true) : null, show: chance(0.6) };
		if (k === 'each')
			return { t: 'each', body: randNodes(depth - 1, ctx, int(1, 2), true), alt: chance(0.4) ? randNodes(depth - 1, ctx, 1, true) : null, count: pick([0, 1, 2, 2]) };
		if (k === 'ce') return { t: 'el', tag: 'x-el', cls: null, slot: null, kids: randNodes(depth - 1, { ...ctx, ce: true }, int(2, 4), false) };
		const kids = randNodes(depth - 1, ctx, int(1, 3), true);
		if (ctx.slotChild) kids.push({ t: 'el', tag: 'b', cls: null, slot: 'x', kids: [{ t: 'text' }] });
		return { t: 'comp', kids };
	}
	if (ctx.html && r < 0.45) return { t: 'html' };
	if (r < 0.5) return { t: 'text' };
	const tag = pick(TAGS);
	const cls = chance(0.5) ? pick(CLASSES) : null;
	const slot = ctx.ce && chance(0.4) ? pick(['x', 'y']) : null;
	const container = tag === 'div' || tag === 'section';
	const kids = container && depth > 0 && chance(0.6) ? randNodes(depth - 1, ctx, int(1, 3), false) : [{ t: 'text' }];
	return { t: 'el', tag, cls, slot, kids };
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
		case 'html':
			return 'html';
		case 'text':
			return 'text';
	}
}

const HTML_CONTENT = '<em></em>';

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
		case 'html':
			return `{@html ${JSON.stringify(HTML_CONTENT)}}`;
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

/** The concrete DOM of the template under the child component `cfg` (the model's `renderI`):
 *  nodes { tag, cls, inst, kids } where `inst` is false for the elements of the markup of the
 *  child component and of `{@html ...}`. */
function render(nodes, cfg, inComp) {
	const out = [];
	for (const n of nodes) {
		if (n.t === 'el') {
			const inst = { tag: n.tag, cls: n.cls, inst: true, slotEl: !!(n.slot && inComp), kids: render(n.kids, cfg, false) };
			if (n.slot && inComp) {
				if (cfg.slotWrap) out.push({ tag: cfg.slotWrap, inst: false, kids: [inst] });
			} else out.push(inst);
		} else if (n.t === 'if') out.push(...render(n.show ? n.cons : (n.alt ?? []), cfg, false));
		else if (n.t === 'each') {
			if (n.count === 0) out.push(...render(n.alt ?? [], cfg, false));
			else for (let i = 0; i < n.count; i++) out.push(...render(n.body, cfg, false));
		} else if (n.t === 'comp') {
			const kids = render(n.kids, cfg, true);
			for (const t of cfg.before ?? []) out.push({ tag: t, inst: false, kids: [] });
			if (cfg.wrap) out.push({ tag: cfg.wrap, inst: false, kids });
			else out.push(...kids);
			for (const t of cfg.after ?? []) out.push({ tag: t, inst: false, kids: [] });
		} else if (n.t === 'html') out.push({ tag: 'em', inst: false, kids: [] });
	}
	return out;
}

/** The children lists of the DOM (with the elements that are not element instances, which
 *  separate siblings), and the ancestor chains of the element instances. */
function domGroups(dom) {
	const groups = [];
	const chains = [];
	const go = (kids, anc) => {
		groups.push(kids);
		for (const k of kids) {
			if (k.inst) chains.push([...anc, k]);
			go(k.kids, k.inst ? [...anc, k] : [...anc, null]);
		}
	};
	go(dom, []);
	return { groups: groups.filter((g) => g.filter((x) => x.inst).length >= 2), chains: chains.filter((c) => c.filter(Boolean).length >= 2) };
}

// ---------------------------------------------------------------------------------------------
// Selectors: a complex selector is a list of { comb: null | 'next' | 'sub' | 'desc' | 'child', sel }

function compoundOf(e) {
	return e.cls && chance(0.5) ? { cls: e.cls } : { tag: e.tag };
}

/** A complex selector of two or three compounds: most of the time read off the DOM (a run of
 *  siblings, or an ancestor chain when `anc`), otherwise random. */
function randComplex(dom, anc) {
	const { groups, chains } = domGroups(dom);
	const all = [];
	const collect = (ks) => ks.forEach((k) => (k.inst && !k.slotEl && all.push(k), collect(k.kids)));
	collect(dom);
	const n = int(2, 3);
	if (anc && chains.length > 0 && chance(0.5)) {
		const c = pick(chains);
		const items = c.map((x, i) => ({ x, i })).filter((p) => p.x);
		const sel = items.slice(-n);
		return sel.map((p, j) => ({ comb: j === 0 ? null : p.i === sel[j - 1].i + 1 ? pick(['child', 'desc']) : 'desc', sel: compoundOf(p.x) }));
	}
	const long = groups.filter((g) => g.filter((x) => x.inst).length >= n);
	if (long.length > 0 && chance(0.75)) {
		const g = pick(long);
		const idx = g.map((x, i) => (x.inst ? i : -1)).filter((i) => i >= 0);
		let k = int(n - 1, idx.length - 1);
		const chosen = [k];
		while (chosen.length < n) {
			const last = chosen[chosen.length - 1];
			const remaining = n - chosen.length;
			chosen.push(chance(0.5) ? last - 1 : int(remaining - 1, last - 1));
		}
		chosen.reverse();
		return chosen.map((c, i) => ({ comb: i === 0 ? null : idx[c] === idx[chosen[i - 1]] + 1 ? 'next' : 'sub', sel: compoundOf(g[idx[c]]) }));
	}
	return Array.from({ length: n }, (_, i) => ({
		comb: i === 0 ? null : pick(anc ? ['next', 'sub', 'desc', 'child'] : ['next', 'sub']),
		sel: compoundOf(all.length > 0 && chance(0.85) ? pick(all) : { tag: pick(TAGS), cls: pick(CLASSES) })
	}));
}

const COMB_TEXT = { next: ' + ', sub: ' ~ ', desc: ' ', child: ' > ' };
const selText = (s) => (s.tag ? s.tag : '.' + s.cls);
const cxText = (rels) => rels.map((r, i) => (i === 0 ? '' : COMB_TEXT[r.comb]) + selText(r.sel)).join('');

let nextSel;
const simpleJson = (s) => (s.tag ? { type: { name: s.tag, ns: null } } : { cls: { name: s.cls } });
const cxJson = (rels) => ({ id: nextSel++, rels: rels.map((r) => ({ id: nextSel++, comb: r.comb, sels: [simpleJson(r.sel)] })) });

function randSheet(dom, anc) {
	const n = int(1, 2);
	return Array.from({ length: n }, (_, i) => ({ list: [randComplex(dom, anc)], prop: PROPS[i] }));
}

function sheetJson(rules) {
	return [
		...rules.map((r) => ({ rule: { sel: r.list.map(cxJson), block: [{ decl: { prop: r.prop[0], value: r.prop[1] } }] } })),
		{ rule: { sel: [cxJson([{ comb: null, sel: { cls: 'probe' } }])], block: [{ decl: { prop: PROBE, value: 'dotted' } }] } }
	];
}

function sheetText(rules) {
	return rules.map((r) => `\t${r.list.map(cxText).join(', ')} {\n\t\t${r.prop[0]}: ${r.prop[1]};\n\t}\n`).join('') + `\t.probe {\n\t\t${PROBE}: dotted;\n\t}\n`;
}

// ---------------------------------------------------------------------------------------------
// Families

const FAMILIES = {
	ce: { ctx: { ceRoot: true }, cfg: {}, child: null, anc: false },
	drop: { ctx: { comps: true, slotChild: true }, cfg: {}, child: '<slot />\n', anc: false },
	wrap: { ctx: { comps: true, slotChild: true }, cfg: { slotWrap: 'span' }, child: '<slot /><span><slot name="x" /></span>\n', anc: false },
	markup: { ctx: { comps: true, html: true }, cfg: null, child: null, anc: true }
};

const MARKUPS = [
	{ cfg: { before: ['b'], after: ['b'] }, child: `<script>\n\tlet { children } = $props();\n</script>\n\n<b></b>{@render children?.()}<b></b>\n` },
	{ cfg: { wrap: 'div' }, child: `<script>\n\tlet { children } = $props();\n</script>\n\n<div>{@render children?.()}</div>\n` }
];

function chooseReqs(fam, out, nested, ruleProps, has) {
	const reqs = [];
	const applies = out.applied.some((a) => a.props.some((q) => ruleProps.includes(q)));
	if (fam === 'markup') {
		reqs.push('css.analysis.sibling', 'css.analysis.descendant', 'css.analysis.child-component');
		if (has.html) reqs.push('css.analysis.html-tag');
	} else {
		reqs.push('css.analysis.sibling');
		if (fam === 'ce') reqs.push('legacy.slot-attr.early.placement');
		else reqs.push('legacy.slot.attribute', fam === 'drop' ? 'legacy.slot.default' : 'legacy.slot.named');
	}
	reqs.push('css.scope.mark');
	if (out.applied.some((a) => a.id !== null && nested.has(a.id) && a.props.some((q) => ruleProps.includes(q)))) reqs.push('css.scope.own-elements');
	if (out.warnings > 0) reqs.push('css.unused.warning');
	if (!applies && out.warnings === 0) return null;
	return reqs;
}

// ---------------------------------------------------------------------------------------------
// Output

function mainSrc(tmpl, rules) {
	let hasComp = false;
	walk(tmpl, (n) => (hasComp ||= n.t === 'comp'));
	return (
		`<script>\n${hasComp ? "\timport Child from './Child.svelte';\n" : ''}\tlet on = $state(true);\n\tlet off = $state(false);\n</script>\n\n` +
		tmpl.map(nodeSrc).join('') +
		`<i class="probe"></i>\n\n<style>\n${sheetText(rules)}</style>\n`
	);
}

const DESCRIPTIONS = {
	ce: 'Elements with a slot attribute inside a custom element are rendered in place and are siblings like any other element (step 2.a.i of PossibleElementSiblings as corrected)',
	drop: 'Components whose last child is an element with a slot attribute, with a child component that has only a default slot: the element is not rendered and does not separate siblings',
	wrap: 'Components whose last child is an element with a slot attribute, with a child component that renders the named slot inside an element of its own',
	markup: 'Components that render their own markup around their children, and {@html} tags'
};

function testSrc(fam, reqs, out, props) {
	const expected = out.applied.map((a) => ({ scoped: a.scoped, props: a.props }));
	return `// Generated by tools/gen-lean-style-int-tests.js from the Lean model of the selector analysis
// with slot attributes, {@html} and the markup of components (formal/lean/SvelteStyle/Integ*.lean,
// Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** For each element below the target in document order (element instances of the component and
 *  elements of the child component and of {@html}): whether it bears the scope, and the properties
 *  that the effective rules of the component give it (\`svelte-model css-int\`). */
const expected = ${JSON.stringify(expected)};
const PROPS = ${JSON.stringify(Object.fromEntries(props))};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`${DESCRIPTIONS[fam]}: the selector analysis keeps every selector that matches (prune_sound_integ, Annex D.8) and agrees with the Lean model on which elements bear the scope and which rules apply, observed with computed styles (client and hydrate only: server rendering has no computed styles)`)},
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
	for (const [fam, F] of Object.entries(FAMILIES)) {
		for (let tries = 0; tries < PER_FAMILY * 20; tries++) {
			const tmpl = randNodes(3, F.ctx, int(2, 4), false);
			const has = { comp: false, html: false, slot: false, ce: false };
			walk(tmpl, (n) => {
				if (n.t === 'comp') has.comp = true;
				if (n.t === 'html') has.html = true;
				if (n.slot) has.slot = true;
				if (n.tag === 'x-el') has.ce = true;
			});
			if (fam === 'ce' && !(has.ce && has.slot)) continue;
			if ((fam === 'drop' || fam === 'wrap' || fam === 'markup') && !has.comp) continue;
			let cfg = F.cfg;
			let child = F.child;
			if (fam === 'markup') {
				const m = pick(MARKUPS);
				cfg = m.cfg;
				child = m.child;
			}
			const dom = render(tmpl, cfg, false);
			const rules = randSheet(dom, F.anc);
			nextId = 1;
			nextSel = 1;
			nestedIds = new Set();
			const template = [...tmpl.map((n) => nodeJson(n)), { el: { id: nextId++, tag: 'i', attrs: [{ attr: { name: 'class', v: { text: { s: 'probe' } } } }], kids: [] } }];
			programs.push({ fam, tmpl, rules, child, has, nested: nestedIds, input: { template, sheet: sheetJson(rules), comp: cfg, html: ['em'] } });
		}
	}
	const [cmd, ...cmdArgs] = args.model.split(' ');
	const raw = execFileSync(cmd, [...cmdArgs, 'css-int'], { cwd: LEAN, input: JSON.stringify(programs.map((p) => p.input)), maxBuffer: 1 << 28 }).toString();
	const outs = JSON.parse(raw);
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-style-int-')) : args.out;
	if (!args.check) fs.rmSync(outDir, { recursive: true, force: true });
	fs.mkdirSync(outDir, { recursive: true });
	const made = {};
	let differing = 0;
	programs.forEach((p, i) => {
		const out = outs[i];
		if (out.error) throw new Error(`${p.fam}: ${out.error}`);
		if (out.errors && out.errors.length) return;
		if ((made[p.fam] ?? 0) >= PER_FAMILY) return;
		const same = (a, b) => JSON.stringify([...a].sort()) === JSON.stringify([...b].sort());
		if (!same(out.used, out.used0) || !same(out.scopedElements, out.scopedElements0) || !same(out.rels, out.rels0)) {
			differing++;
			return;
		}
		const reqs = chooseReqs(p.fam, out, p.nested, p.rules.map((r) => r.prop[0]), p.has);
		if (!reqs) return;
		const name = `${p.fam}-${String(made[p.fam] ?? 0).padStart(3, '0')}`;
		made[p.fam] = (made[p.fam] ?? 0) + 1;
		const dir = path.join(outDir, name);
		fs.mkdirSync(dir, { recursive: true });
		fs.writeFileSync(path.join(dir, 'main.svelte'), mainSrc(p.tmpl, p.rules));
		if (p.has.comp) fs.writeFileSync(path.join(dir, 'Child.svelte'), p.child);
		fs.writeFileSync(path.join(dir, 'test.js'), testSrc(p.fam, reqs, out, p.rules.map((r) => r.prop)));
	});
	if (args.check) {
		const diff = (a, b) => {
			const fa = fs.readdirSync(a, { recursive: true }).sort();
			const fb = fs.existsSync(b) ? fs.readdirSync(b, { recursive: true }).sort() : [];
			if (JSON.stringify(fa) !== JSON.stringify(fb)) return true;
			return fa.some((f) => fs.statSync(path.join(a, f)).isFile() && fs.readFileSync(path.join(a, f), 'utf8') !== fs.readFileSync(path.join(b, f), 'utf8'));
		};
		if (diff(outDir, args.out)) {
			console.error('tests/suite/90-formal-style-int is out of date: run node tools/gen-lean-style-int-tests.js');
			process.exit(1);
		}
		console.log('up to date');
	} else {
		console.log(`wrote ${Object.values(made).reduce((a, b) => a + b, 0)} tests to ${path.relative(ROOT, outDir)} (${JSON.stringify(made)}); ${differing} programs on which step 4.b as specified and as corrected differ were not written`);
	}
}

main();
