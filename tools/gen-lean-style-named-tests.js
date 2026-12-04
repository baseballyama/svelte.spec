#!/usr/bin/env node
/**
 * Generator of conformance tests from the Lean model of the selector analysis with named slots
 * placed anywhere in the markup of a child component (Annex D.8, spec/93-annex-d-formal/08-style.md;
 * formal/lean/SvelteStyle/R17Named*.lean, row 17 of sec-annex-d-coverage).
 *
 *   node tools/gen-lean-style-named-tests.js [--count N] [--seed S] [--out DIR] [--model "CMD ..."] [--check]
 *
 * `prune_sound_named` proves that PruneStyleSheet as specified (step 2.a.i and step 4.b of
 * PossibleElementSiblings as corrected for `slot` attributes) keeps every selector of the extended
 * fragment that matches an element instance of a render of `RendN` (a component places its default
 * slot content and its named slot contents anywhere in its own markup), when no relative selector on
 * a side of a sibling combinator is matched by an element with a `slot` attribute in the children of
 * a component. `documentN_rendersN` proves that the document `svelte-model css-named` renders is such
 * a render (when `renderOK` is true, which the generator asserts), so `cssNamed_sound` and
 * `cssNamed_sound_lead` (formal/lean/SvelteStyle/R17NamedExec.lean) apply to the documents the
 * tests check. The tests exercise four legacy child components:
 *
 * - `before-NNN`: `<slot name="x" /><slot />`;
 * - `after-NNN`: `<slot /><slot name="x" />`;
 * - `wrap-NNN`: `<span><slot name="x" /></span><slot />`;
 * - `top-NNN`: `<slot name="x" />` (the default slot content is not rendered);
 * - `lead-NNN`: `<slot />`, with every complex selector beginning with `:root`, `:global(main)`,
 *   `:global(body)` or `:root :global(main)` and a descendant combinator, which
 *   `prune_sound_lead_named` (formal/lean/SvelteStyle/R17Global.lean) covers: the selector is kept
 *   as soon as the part after the leading global selectors matches, whatever the leading ones match
 *   (the root element, `body`, the target `<main>`, or nothing).
 *
 * Each `<Child>` has one `<b slot="x">` among its children, at a random position. The selectors are
 * read off runs of siblings of the rendered DOM; some of them name the `<b>` (the only `b` element of
 * the template), which is outside the hypothesis of `prune_sound_named`, so for them the expected
 * values follow the algorithm of the specification, which is normative also where it does not
 * over-approximate (the NOTE of sec-css-selector-analysis). The theorems are about kept selectors
 * only: in a test in which no rule applies to an element, and for the scoping and the warnings of
 * every test, the expected values come from the algorithm of the model, not from a theorem. The model (`svelte-model css-named`)
 * gives the `css_unused_selector` warnings and, for every element below the target in document order,
 * whether it bears the scope and which properties apply; the test mounts the component (client and
 * hydrate) and checks them with computed styles.
 *
 * Programs on which step 4.b of NestedSiblings as specified and before its correction differ (the
 * reference implements the latter, sec-annex-f-css-slot-nested) are not written.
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
const SUITE_DIR = path.join(ROOT, 'tests', 'suite', '90-formal-style-named');

const { values: args } = parseArgs({
	options: {
		count: { type: 'string', default: '12' },
		seed: { type: 'string', default: '17' },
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
	['border-right-style', 'dotted'],
	['float', 'left']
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
		kids.splice(int(0, kids.length), 0, { t: 'el', tag: 'b', cls: null, slot: 'x', kids: [{ t: 'text' }] });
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
// Selectors: a complex selector is a list of { comb: null | 'next' | 'sub', sel }

function compoundOf(e) {
	return e.cls && chance(0.5) ? { cls: e.cls } : { tag: e.tag };
}

/** A complex selector of two or three compounds joined by `+` and `~`: most of the time read off a
 *  run of siblings of the DOM, otherwise random. */
function randComplex(dom) {
	const groups = domGroups(dom);
	const all = [];
	const collect = (ks) => ks.forEach((k) => (k.inst && all.push(k), collect(k.kids)));
	collect(dom);
	const n = chance(0.7) ? 2 : 3;
	const long = groups.filter((g) => g.filter((x) => x.inst).length >= n);
	if (long.length > 0 && chance(0.8)) {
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
		comb: i === 0 ? null : pick(['next', 'sub']),
		sel: compoundOf(all.length > 0 && chance(0.85) ? pick(all) : { tag: pick(TAGS), cls: pick(CLASSES) })
	}));
}

const COMB_TEXT = { next: ' + ', sub: ' ~ ' };
const selText = (s) => (s.tag ? s.tag : '.' + s.cls);
const cxText = (rels) => rels.map((r, i) => (i === 0 ? '' : COMB_TEXT[r.comb]) + selText(r.sel)).join('');

let nextSel;
const simpleJson = (s) => (s.tag ? { type: { name: s.tag, ns: null } } : { cls: { name: s.cls } });
const cxJson = (rels, lead = null) => {
	const id = nextSel++;
	const pre = lead ? lead.json().map((sels, i) => ({ id: nextSel++, comb: i === 0 ? null : 'desc', sels })) : [];
	const own = rels.map((r, i) => ({ id: nextSel++, comb: i === 0 && lead ? 'desc' : r.comb, sels: [simpleJson(r.sel)] }));
	return { id, rels: [...pre, ...own] };
};

/** The leading relative selectors of the `lead` family (css.global.root, css.global.fn): their text
 *  and the simple selectors of each of them. */
const globalOf = (tag) => [{ pc: { name: 'global', args: [{ id: nextSel++, rels: [{ id: nextSel++, comb: null, sels: [{ type: { name: tag, ns: null } }] }] }] } }];
const LEADS = [
	{ text: ':root', json: () => [[{ pc: { name: 'root', args: null } }]] },
	{ text: ':global(main)', json: () => [globalOf('main')] },
	{ text: ':global(body)', json: () => [globalOf('body')] },
	{ text: ':root :global(main)', json: () => [[{ pc: { name: 'root', args: null } }], globalOf('main')] }
];

function randSheet(dom) {
	const n = int(1, 2);
	return Array.from({ length: n }, (_, i) => ({ list: [randComplex(dom)], prop: PROPS[i] }));
}

function sheetJson(rules) {
	return [
		...rules.map((r) => ({ rule: { sel: r.list.map((c) => cxJson(c, r.lead ?? null)), block: [{ decl: { prop: r.prop[0], value: r.prop[1] } }] } })),
		{ rule: { sel: [cxJson([{ comb: null, sel: { cls: 'probe' } }])], block: [{ decl: { prop: PROBE, value: 'dotted' } }] } }
	];
}

function sheetText(rules) {
	return rules.map((r) => `\t${r.list.map((c) => (r.lead ? r.lead.text + ' ' : '') + cxText(c)).join(', ')} {\n\t\t${r.prop[0]}: ${r.prop[1]};\n\t}\n`).join('') + `\t.probe {\n\t\t${PROBE}: dotted;\n\t}\n`;
}

// ---------------------------------------------------------------------------------------------
// Families

const FAMILIES = {
	before: { layout: [{ named: { name: 'x' } }, 'dflt'], child: '<slot name="x" /><slot />\n' },
	after: { layout: ['dflt', { named: { name: 'x' } }], child: '<slot /><slot name="x" />\n' },
	wrap: { layout: [{ wrap: { tag: 'span', kids: [{ named: { name: 'x' } }] } }, 'dflt'], child: '<span><slot name="x" /></span><slot />\n' },
	top: { layout: [{ named: { name: 'x' } }], child: '<slot name="x" />\n' },
	lead: { layout: ['dflt'], child: '<slot />\n' }
};

const DESCRIPTIONS = {
	before: 'A child component that renders its named slot before its default slot',
	after: 'A child component that renders its named slot after its default slot',
	wrap: 'A child component that renders its named slot inside an element of its own, before its default slot',
	top: 'A child component that renders only its named slot',
	lead: 'A child component that renders its default slot, and complex selectors that begin with :root or :global(...) and a descendant combinator'
};

function namesPassed(rules) {
	return rules.some((r) => r.list.some((rels) => rels.some((x) => x.sel.tag === 'b')));
}

function chooseReqs(fam, rules, out, nested, ruleProps) {
	const reqs = fam === 'lead'
		? ['css.analysis.sibling', 'css.analysis.descendant', 'legacy.slot.default', 'css.scope.mark']
		: ['css.analysis.sibling', 'legacy.slot.attribute', 'legacy.slot.named', ...(fam === 'top' ? [] : ['legacy.slot.default']), 'css.scope.mark']; // the child of `top` has no default slot
	if (rules.some((r) => r.lead && r.lead.text.includes(':root'))) reqs.push('css.global.root');
	if (rules.some((r) => r.lead && r.lead.text.includes(':global('))) reqs.push('css.global.fn');
	const applies = out.applied.some((a) => a.props.some((q) => ruleProps.includes(q)));
	if (out.applied.some((a) => a.id !== null && nested.has(a.id) && a.props.some((q) => ruleProps.includes(q)))) reqs.push('css.scope.own-elements');
	if (out.warnings > 0) reqs.push('css.unused.warning');
	if (!applies && out.warnings === 0) return null;
	return reqs;
}

// ---------------------------------------------------------------------------------------------
// Output

function mainSrc(tmpl, rules) {
	return (
		`<script>\n\timport Child from './Child.svelte';\n\tlet on = $state(true);\n\tlet off = $state(false);\n</script>\n\n` +
		tmpl.map(nodeSrc).join('') +
		`<i class="probe"></i>\n\n<style>\n${sheetText(rules)}</style>\n`
	);
}

function testSrc(fam, reqs, out, props, passed) {
	const expected = out.applied.map((a) => ({ scoped: a.scoped, props: a.props }));
	const ruleProps = props.map((q) => q[0]);
	const matches = out.applied.some((a) => a.props.some((q) => ruleProps.includes(q)));
	const cover = passed && fam !== 'lead'
		? 'a selector names the element with the slot attribute, which is outside the hypothesis of prune_sound_named: the expected values follow the algorithm of the specification, which is normative where the analysis does not over-approximate (NOTE of sec-css-selector-analysis)'
		: !matches
		? 'no rule applies to an element of the rendered document, so the test observes no consequence of the soundness theorems of Annex D.8: the expected scoping and warnings follow the algorithm of the specification'
		: fam === 'lead'
		? 'cssNamed_sound_lead (Annex D.8) proves that every selector whose relative selectors after the leading global ones match element instances of the rendered document is kept, whatever the leading ones match'
		: 'no selector names the element with the slot attribute, so cssNamed_sound (Annex D.8) proves that every selector that matches an element instance of the rendered document is kept';
	return `// Generated by tools/gen-lean-style-named-tests.js from the Lean model of the selector analysis
// with named slots anywhere in the markup of a child component (formal/lean/SvelteStyle/R17Named*.lean, R17Global.lean,
// Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** For each element below the target in document order (element instances of the component and
 *  elements of the child component): whether it bears the scope, and the properties that the
 *  effective rules of the component give it (\`svelte-model css-named\`). */
const expected = ${JSON.stringify(expected)};
const PROPS = ${JSON.stringify(Object.fromEntries(props))};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`${DESCRIPTIONS[fam]}; ${cover}. The test checks which elements bear the scope and which rules apply with computed styles (client and hydrate only: server rendering has no computed styles), and the css_unused_selector warnings`)},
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
			const tmpl = randNodes(3, int(2, 4), false);
			let hasComp = false;
			walk(tmpl, (n) => (hasComp ||= n.t === 'comp'));
			if (!hasComp) continue;
			const dom = render(tmpl, F.layout, false);
			const rules = randSheet(dom);
			if (fam === 'lead') for (const r of rules) r.lead = pick(LEADS);
			nextId = 1;
			nextSel = 1;
			nestedIds = new Set();
			const template = [...tmpl.map((n) => nodeJson(n)), { el: { id: nextId++, tag: 'i', attrs: [{ attr: { name: 'class', v: { text: { s: 'probe' } } } }], kids: [] } }];
			programs.push({ fam, tmpl, rules, nested: nestedIds, passed: namesPassed(rules), input: { template, sheet: sheetJson(rules), layout: F.layout } });
		}
	}
	const [cmd, ...cmdArgs] = args.model.split(' ');
	const raw = execFileSync(cmd, [...cmdArgs, 'css-named'], { cwd: LEAN, input: JSON.stringify(programs.map((p) => p.input)), maxBuffer: 1 << 28 }).toString();
	const outs = JSON.parse(raw);
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-style-named-')) : args.out;
	if (!args.check) fs.rmSync(outDir, { recursive: true, force: true });
	fs.mkdirSync(outDir, { recursive: true });
	const made = {};
	const madePassed = {};
	let differing = 0;
	programs.forEach((p, i) => {
		const out = outs[i];
		if (out.error) throw new Error(`${p.fam}: ${out.error}`);
		// the hypotheses of documentN_rendersN (R17NamedExec.lean)
		if (out.renderOK !== true) throw new Error(`${p.fam}: renderOK is false`);
		if (out.errors && out.errors.length) return;
		if ((made[p.fam] ?? 0) >= PER_FAMILY) return;
		// step 4.b as specified and before its correction (as the reference implements it,
		// sec-annex-f-css-slot-nested) must agree, so that the tests are about the placement of
		// the named slot only
		const same = (a, b) => JSON.stringify([...a].sort()) === JSON.stringify([...b].sort());
		if (!same(out.used, out.used0) || !same(out.scopedElements, out.scopedElements0) || !same(out.rels, out.rels0)) {
			differing++;
			return;
		}
		// half of each family names the element with the slot attribute
		const k = made[p.fam] ?? 0;
		const wantPassed = p.fam === 'lead' ? p.passed : k % 2 === 1;
		if (p.passed !== wantPassed) return;
		const reqs = chooseReqs(p.fam, p.rules, out, p.nested, p.rules.map((r) => r.prop[0]));
		if (!reqs) return;
		const name = `${p.fam}-${String(k).padStart(3, '0')}`;
		made[p.fam] = k + 1;
		if (p.passed) madePassed[p.fam] = (madePassed[p.fam] ?? 0) + 1;
		const dir = path.join(outDir, name);
		fs.mkdirSync(dir, { recursive: true });
		fs.writeFileSync(path.join(dir, 'main.svelte'), mainSrc(p.tmpl, p.rules));
		fs.writeFileSync(path.join(dir, 'Child.svelte'), FAMILIES[p.fam].child);
		fs.writeFileSync(path.join(dir, 'test.js'), testSrc(p.fam, reqs, out, p.rules.map((r) => r.prop), p.passed));
	});
	if (args.check) {
		const diff = (a, b) => {
			const fa = fs.readdirSync(a, { recursive: true }).sort();
			const fb = fs.existsSync(b) ? fs.readdirSync(b, { recursive: true }).sort() : [];
			if (JSON.stringify(fa) !== JSON.stringify(fb)) return true;
			return fa.some((f) => fs.statSync(path.join(a, f)).isFile() && fs.readFileSync(path.join(a, f), 'utf8') !== fs.readFileSync(path.join(b, f), 'utf8'));
		};
		if (diff(outDir, args.out)) {
			console.error('tests/suite/90-formal-style-named is out of date: run node tools/gen-lean-style-named-tests.js');
			process.exit(1);
		}
		console.log('up to date');
	} else {
		console.log(`wrote ${Object.values(made).reduce((a, b) => a + b, 0)} tests to ${path.relative(ROOT, outDir)} (${JSON.stringify(made)}; naming the element with the slot attribute: ${JSON.stringify(madePassed)}); ${differing} programs on which step 4.b as specified and before its correction differ were not written`);
	}
}

main();
