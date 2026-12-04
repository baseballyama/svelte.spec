#!/usr/bin/env node
/**
 * Generator of conformance tests from the Lean model of the selector analysis for `:root` other
 * than at the start of a complex selector (Annex D.8, spec/93-annex-d-formal/08-style.md;
 * formal/lean/SvelteStyle/R17Root.lean and R17RootExamples.lean, row 17 of sec-annex-d-coverage).
 *
 *   node tools/gen-lean-style-root-tests.js [--count N] [--seed S] [--out DIR] [--model "CMD ..."] [--check]
 *
 * Two families, each with a template of elements, blocks and legacy child components to which
 * elements are passed with `slot="x"` (the layouts of `90-formal-style-named`, or no component):
 *
 * - `trail-NNN`: every complex selector is `R :root`, `R > :root`, `R + :root` or `R ~ :root`, where
 *   `R` is one or two compound selectors joined by a descendant or child combinator. The whole
 *   selector matches no element (`matchesWith_root_inner`). Step 1 of Truncate
 *   (sec-matchingselectors) cuts the trailing `:root`, so the analysis decides it on `R` alone:
 *   `cssSlots_keep_trail` (with `prune_keep_trail_named`) proves that it is kept, without a
 *   `css_unused_selector` warning, as soon as `R` matches an element instance of the document that
 *   `svelte-model css-slots` renders. When `R` matches nothing, the expected warning and scoping
 *   follow the algorithm of the specification as the model executes it.
 * - `lead-NNN`: every complex selector is `:root + X` or `:root ~ X` with one compound `X`. It
 *   matches no element (`matchesWith_root_sib`); the analysis keeps it when some candidate `X` has no
 *   element parent (step 4.d of sec-applycombinator). No theorem states which of these selectors
 *   are kept: the expectations are those of the executable algorithm only.
 *
 * The expected values are the marks of the analysis as specified (`usedP`, `scopedElementsP`,
 * `relsP`, `warningsP` of `css-slots`); a program is written only when they equal those of `slotV`
 * (from which `applied` is computed) and when step 4.b as specified and before its correction agree
 * (`css-named`), as in `90-formal-style-slots`.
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
const SUITE_DIR = path.join(ROOT, 'tests', 'suite', '90-formal-style-root');

const { values: args } = parseArgs({
	options: {
		count: { type: 'string', default: '12' },
		seed: { type: 'string', default: '1718' },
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
	return e.cls && chance(0.5) ? { cls: e.cls } : { tag: e.tag };
}
const randCompound = () => (chance(0.5) ? { tag: pick([...TAGS, 'b']) } : { cls: pick(CLASSES) });

/** `R <cb> :root`: `R` is one compound, or two joined by ` ` or ` > `, read off the DOM most of the
 *  time; the relative selectors are { comb, sel } with sel null for `:root`. */
function randTrail(dom) {
	const all = allInsts(dom);
	const fromDom = all.length > 0 && chance(0.75);
	let R;
	if (chance(0.6)) R = [{ comb: null, sel: fromDom ? compoundOf(pick(all).k) : randCompound() }];
	else {
		const withParent = all.filter((x) => x.parent);
		if (fromDom && withParent.length > 0) {
			const x = pick(withParent);
			R = [{ comb: null, sel: compoundOf(x.parent) }, { comb: chance(0.5) ? 'child' : 'desc', sel: compoundOf(x.k) }];
		} else R = [{ comb: null, sel: randCompound() }, { comb: pick(['desc', 'child']), sel: randCompound() }];
	}
	return [...R, { comb: pick(['desc', 'child', 'next', 'sub']), sel: null }];
}

/** `:root + X` or `:root ~ X`. */
function randLead(dom) {
	const all = allInsts(dom);
	const sel = all.length > 0 && chance(0.8) ? compoundOf(pick(all).k) : randCompound();
	return [{ comb: null, sel: null }, { comb: pick(['next', 'sub']), sel }];
}

const cxText = (rels) => rels.map((r, i) => (i === 0 ? '' : COMB_TEXT[r.comb]) + (r.sel ? selText(r.sel) : ':root')).join('');

let nextSel;
const cxJson = (rels) => ({ id: nextSel++, rels: rels.map((r) => ({ id: nextSel++, comb: r.comb, sels: r.sel ? [simpleJson(r.sel)] : ROOT_JSON })) });

function sheetJson(rules) {
	return [
		...rules.map((r) => ({ rule: { sel: [cxJson(r.cx)], block: [{ decl: { prop: r.prop[0], value: r.prop[1] } }] } })),
		{ rule: { sel: [cxJson([{ comb: null, sel: { cls: 'probe' } }])], block: [{ decl: { prop: PROBE, value: 'dotted' } }] } }
	];
}

function sheetText(rules) {
	return rules.map((r) => `\t${cxText(r.cx)} {\n\t\t${r.prop[0]}: ${r.prop[1]};\n\t}\n`).join('') + `\t.probe {\n\t\t${PROBE}: dotted;\n\t}\n`;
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
	const reqs = ['css.global.root'];
	if (fam === 'lead') reqs.push('css.analysis.sibling');
	if (fam === 'trail' && rules.some((r) => r.cx.some((x, i) => i > 0 && x.sel && (x.comb === 'desc' || x.comb === 'child')))) reqs.push('css.analysis.descendant');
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
	trail: 'Complex selectors that end with :root after a descendant, child, next-sibling or subsequent-sibling combinator: they match no element, and step 1 of Truncate (sec-matchingselectors) cuts the trailing :root, so the analysis decides them on the part before it; cssSlots_keep_trail (Annex D.8) proves that such a selector is kept, without a css_unused_selector warning, as soon as that part matches an element instance of the rendered document',
	lead: 'Complex selectors :root + X and :root ~ X: they match no element, and the analysis keeps them when some candidate X has no element parent (step 4.d of sec-applycombinator); the expected values are those of the algorithm of the specification as the Lean model executes it (Annex D.8), not of a theorem'
};

function testSrc(fam, lay, reqs, out, props, kept) {
	const expected = out.applied.map((a) => ({ scoped: a.scoped, props: a.props }));
	return `// Generated by tools/gen-lean-style-root-tests.js from the Lean model of the selector analysis
// for :root other than at the start of a complex selector (formal/lean/SvelteStyle/R17Root*.lean,
// Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** For each element below the target in document order (element instances of the component and
 *  elements of the child component): whether it bears the scope, and the properties that the
 *  effective rules of the component give it (\`svelte-model css-slots\`). No rule but .probe applies to
 *  an element: every other selector contains :root after a combinator or before + or ~. */
const expected = ${JSON.stringify(expected)};
const PROPS = ${JSON.stringify(Object.fromEntries(props))};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`${DESCRIPTIONS[fam]}. Child layout: ${lay}; selectors kept by the analysis: ${kept}. The test checks which elements bear the scope and that no rule applies (client and hydrate only: server rendering has no computed styles), and the css_unused_selector warnings`)},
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
	for (const fam of ['trail', 'lead']) {
		for (let tries = 0; tries < PER_FAMILY * 20; tries++) {
			const lay = pick(Object.keys(LAYOUTS));
			let tmpl = randNodes(3, int(2, 4), false);
			let hasComp = false;
			walk(tmpl, (n) => (hasComp ||= n.t === 'comp'));
			if (lay === 'none' && hasComp) continue;
			if (lay !== 'none' && !hasComp) continue;
			const dom = render(tmpl, LAYOUTS[lay].layout, false);
			const rules = Array.from({ length: int(1, 2) }, (_, i) => ({ cx: fam === 'trail' ? randTrail(dom) : randLead(dom), prop: PROPS[i] }));
			nextId = 1;
			nextSel = 1;
			nestedIds = new Set();
			const template = [...tmpl.map((n) => nodeJson(n)), { el: { id: nextId++, tag: 'i', attrs: [{ attr: { name: 'class', v: { text: { s: 'probe' } } } }], kids: [] } }];
			const sheet = sheetJson(rules);
			programs.push({ fam, lay, tmpl, rules, hasComp, ruleIds: sheet.slice(0, rules.length).map((r) => r.rule.sel[0].id), input: { template, sheet, layout: LAYOUTS[lay].layout } });
		}
	}
	const [cmd, ...cmdArgs] = args.model.split(' ');
	const run = (sub) => JSON.parse(execFileSync(cmd, [...cmdArgs, sub], { cwd: LEAN, input: JSON.stringify(programs.map((p) => p.input)), maxBuffer: 1 << 28 }).toString());
	const outs = run('css-slots');
	const outsN = run('css-named');
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-style-root-')) : args.out;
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
		if (out.applied.some((a) => a.props.some((q) => q !== PROBE))) throw new Error(`${p.fam}: a :root selector applies to an element`);
		if (!same(outN.used, outN.used0) || !same(outN.scopedElements, outN.scopedElements0) || !same(outN.rels, outN.rels0)) {
			stat.skipped4b++;
			return;
		}
		if (!(same(out.used, out.usedP) && same(out.scopedElements, out.scopedElementsP) && same(out.rels, out.relsP) && out.warnings === out.warningsP)) {
			stat.skippedSlotV++;
			return;
		}
		if ((made[p.fam] ?? 0) >= PER_FAMILY) return;
		const kept = p.rules.map((r, j) => `${cxText(r.cx)} ${out.usedP.includes(p.ruleIds[j]) ? 'kept' : 'removed'}`).join(', ');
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
			console.error('tests/suite/90-formal-style-root is out of date: run node tools/gen-lean-style-root-tests.js');
			process.exit(1);
		}
		console.log('up to date');
	} else {
		console.log(`wrote ${Object.values(made).reduce((a, b) => a + b, 0)} tests to ${path.relative(ROOT, outDir)} (${JSON.stringify(made)}); of ${programs.length} programs, ${stat.skippedSlotV} on which slotV and the specification differ and ${stat.skipped4b} on which step 4.b as specified and before its correction differ were skipped; selectors of the written tests: ${stat.kept} kept, ${stat.removed} removed`);
	}
}

main();
