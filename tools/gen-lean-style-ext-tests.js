#!/usr/bin/env node
/**
 * Generator of conformance tests from the Lean model of the sibling search of chapter 17
 * (Annex D.8, spec/93-annex-d-formal/08-style.md; formal/lean/SvelteStyle/ExtSiblings.lean).
 *
 *   node tools/gen-lean-style-ext-tests.js [--count N] [--seed S] [--out DIR] [--model "CMD ..."] [--check]
 *
 * `sibHypDoc_sib` proves that the corrected PossibleElementSiblings (sec-possibleelementsiblings)
 * finds the previous sibling and every preceding sibling of every element instance of a render of
 * a template made of elements, text, if, each and key blocks, `svelte:element` and components that
 * render their children once, without `slot` attributes; so `prune_sound_sib` keeps every selector
 * with `+` and `~` that matches an element instance. The tests exercise these templates:
 *
 * - `blocks-NNN`: elements, text, if blocks (with and without `{:else}`), each blocks (0, 1 or 2
 *   iterations, with and without `{:else}`) and key blocks, nested;
 * - `dyn-NNN`: the same with `svelte:element`, some of which render nothing (`this={null}`);
 * - `comp-NNN`: the same with a component that renders its children once, in place, at the top
 *   level of a fragment of an element or of the root (not directly inside a block or in the
 *   children of another component: NestedSiblings scans such a component, which is the defect
 *   sec-annex-f-css-sibling-nested of the reference, tested by `90-formal-style-full/corrections-*`).
 *
 * Each component has one or two rules whose complex selectors are two or three compounds (a type or
 * a class) joined by `+` and `~`, each with one declaration of its own non-inherited property, and a
 * `.probe` rule. The model (`svelte-model css-full`: PruneStyleSheet with the corrected analysis,
 * `pruneFix`, and the effective style sheet) gives the `css_unused_selector` warnings and, for every
 * element of the concrete render in document order, whether it bears the scope and which
 * properties apply; the test mounts the component (client and hydrate) and checks them with
 * computed styles. The concrete render is a render of `RendersE` (each component renders its
 * children once), so every selector that matches an element of the test's DOM is kept by the
 * model, as `prune_sound_sib` proves.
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
const SUITE_DIR = path.join(ROOT, 'tests', 'suite', '90-formal-style-ext');

const { values: args } = parseArgs({
	options: {
		count: { type: 'string', default: '16' },
		seed: { type: 'string', default: '7' },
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
// Nodes: { t: 'el', tag, cls, kids } | { t: 'dyn', tag (null: renders nothing), cls, kids }
//      | { t: 'if', cons, alt, show } | { t: 'each', body, alt, count } | { t: 'key', body }
//      | { t: 'comp', kids } | { t: 'text' }

const TAGS = ['div', 'p', 'section', 'span', 'b'];
const CLASSES = ['a', 'b'];
const PROBE = 'outline-style';
const PROPS = [
	['border-top-style', 'dotted'],
	['border-right-style', 'dotted'],
	['float', 'left'],
	['clear', 'both']
];

/** A random fragment. `opts.dyn`: `svelte:element` nodes; `opts.comp`: components, never directly
 *  inside a block or the children of a component (`inBlock`). Elements only nest inside `div` and `section`, so that the HTML parser
 *  keeps the structure of the template. */
function randNodes(depth, opts, n, inBlock) {
	const out = [];
	for (let i = 0; i < n; i++) out.push(randNode(depth, opts, inBlock));
	return out;
}

function randNode(depth, opts, inBlock) {
	const r = rand();
	if (depth > 0 && r < 0.4) {
		const kinds = ['if', 'if', 'each', 'each', 'key'];
		if (opts.comp && !inBlock) kinds.push('comp', 'comp', 'comp');
		const k = pick(kinds);
		if (k === 'if')
			return { t: 'if', cons: randNodes(depth - 1, opts, int(1, 2), true), alt: chance(0.5) ? randNodes(depth - 1, opts, int(1, 2), true) : null, show: chance(0.6) };
		if (k === 'each')
			return { t: 'each', body: randNodes(depth - 1, opts, int(1, 2), true), alt: chance(0.4) ? randNodes(depth - 1, opts, 1, true) : null, count: pick([0, 1, 2, 2]) };
		if (k === 'key') return { t: 'key', body: randNodes(depth - 1, opts, int(1, 2), true) };
		return { t: 'comp', kids: randNodes(depth - 1, opts, int(1, 3), true) };
	}
	if (r < 0.48) return { t: 'text' };
	const tag = pick(TAGS);
	const cls = chance(0.5) ? pick(CLASSES) : null;
	const container = tag === 'div' || tag === 'section';
	const kids = container && depth > 0 && chance(0.5) ? randNodes(depth - 1, opts, int(1, 3), false) : [{ t: 'text' }];
	if (opts.dyn && chance(0.35)) return { t: 'dyn', tag: chance(0.3) ? null : tag, cls, kids };
	return { t: 'el', tag, cls, kids };
}

let nextId;
/** Ids of the elements inside a block or inside the children of a component: the cases that
 *  css.scope.own-elements names explicitly. */
let nestedIds;
const clsAttrJson = (cls) => (cls ? [{ attr: { name: 'class', v: { text: { s: cls } } } }] : []);

/** The JSON form of `SvelteStyle.Node` (formal/lean/SvelteStyle/Template.lean). */
function nodeJson(n, nested = false) {
	const kid = (k) => nodeJson(k, nested);
	const inner = (k) => nodeJson(k, true);
	const id = () => {
		if (nested) nestedIds.add(nextId);
		return nextId++;
	};
	switch (n.t) {
		case 'el':
			return { el: { id: id(), tag: n.tag, attrs: clsAttrJson(n.cls), kids: n.kids.map(kid) } };
		case 'dyn':
			return { dyn: { id: id(), rt: n.tag, attrs: clsAttrJson(n.cls), kids: n.kids.map(kid) } };
		case 'if':
			return { cond: { frags: [n.cons.map(inner), n.alt ? n.alt.map(inner) : null], pick: n.show ? 0 : 1 } };
		case 'each':
			return { each: { body: n.body.map(inner), alt: n.alt ? n.alt.map(inner) : null, count: n.count } };
		case 'key':
			return { cond: { frags: [n.body.map(inner)], pick: 0 } };
		case 'comp':
			return { comp: { kids: n.kids.map(inner) } };
		case 'text':
			return 'text';
	}
}

const clsSrc = (cls) => (cls ? ` class="${cls}"` : '');

function nodeSrc(n) {
	switch (n.t) {
		case 'el':
			return `<${n.tag}${clsSrc(n.cls)}>${n.kids.map(nodeSrc).join('')}</${n.tag}>`;
		case 'dyn':
			return `<svelte:element this={${n.tag ? `'${n.tag}'` : 'null'}}${clsSrc(n.cls)}>${n.kids.map(nodeSrc).join('')}</svelte:element>`;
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

/** The children of each element of the concrete render (and of the root), as lists of
 *  (tag, class) pairs in document order: the selectors are drawn from them so that most rules
 *  match. */
function siblingGroups(nodes) {
	const groups = [];
	const level = (ns) => {
		const out = [];
		const go = (xs) => {
			for (const n of xs) {
				if (n.t === 'el' || (n.t === 'dyn' && n.tag)) {
					out.push({ tag: n.tag, cls: n.cls });
					groups.push(level(n.kids));
				} else if (n.t === 'if') go(n.show ? n.cons : (n.alt ?? []));
				else if (n.t === 'each') {
					if (n.count === 0) go(n.alt ?? []);
					else for (let i = 0; i < n.count; i++) go(n.body);
				} else if (n.t === 'key') go(n.body);
				else if (n.t === 'comp') go(n.kids);
			}
		};
		go(ns);
		return out;
	};
	groups.push(level(nodes));
	return groups.filter((g) => g.length > 0);
}

// ---------------------------------------------------------------------------------------------
// Selectors: a complex selector is a list of { comb: null | 'next' | 'sub', sel: { tag } | { cls } }

function compoundOf(e) {
	return e.cls && chance(0.5) ? { cls: e.cls } : { tag: e.tag };
}

/** A complex selector of two or three compounds joined by `+` and `~`: most of the time read off
 *  a run of siblings of the render (so that it matches), otherwise random. */
function randComplex(groups) {
	const n = int(2, 3);
	const long = groups.filter((g) => g.length >= n);
	if (long.length > 0 && chance(0.75)) {
		const g = pick(long);
		const idx = [int(n - 1, g.length - 1)];
		while (idx.length < n) {
			const last = idx[idx.length - 1];
			const remaining = n - idx.length;
			idx.push(chance(0.5) ? last - 1 : int(remaining - 1, last - 1));
		}
		idx.reverse();
		return idx.map((k, i) => ({ comb: i === 0 ? null : k === idx[i - 1] + 1 ? 'next' : 'sub', sel: compoundOf(g[k]) }));
	}
	const all = groups.flat();
	return Array.from({ length: n }, (_, i) => ({
		comb: i === 0 ? null : pick(['next', 'sub']),
		sel: compoundOf(all.length > 0 && chance(0.85) ? pick(all) : { tag: pick(TAGS), cls: pick(CLASSES) })
	}));
}

const selText = (s) => (s.tag ? s.tag : '.' + s.cls);
const cxText = (rels) => rels.map((r, i) => (i === 0 ? '' : r.comb === 'next' ? ' + ' : ' ~ ') + selText(r.sel)).join('');

let nextSel;
const simpleJson = (s) => (s.tag ? { type: { name: s.tag, ns: null } } : { cls: { name: s.cls } });
const cxJson = (rels) => ({ id: nextSel++, rels: rels.map((r) => ({ id: nextSel++, comb: r.comb, sels: [simpleJson(r.sel)] })) });

function randSheet(groups) {
	const n = int(1, 2);
	return Array.from({ length: n }, (_, i) => ({ list: [randComplex(groups)], prop: PROPS[i] }));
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
	blocks: { opts: {}, depth: 3 },
	dyn: { opts: { dyn: true }, depth: 3 },
	comp: { opts: { comp: true }, depth: 3 }
};

/** css.scope.own-elements only when a rule applies to an element inside a block or inside the
 *  children of a component (the computed style observes it). css.scope.unused is not cited: the
 *  renders of these tests are renders of `RendersE`, so by `prune_sound_sib` an unused selector
 *  matches no element of the DOM anyway, and the test cannot tell its removal from not matching. */
function chooseReqs(famName, out, nested, ruleProps) {
	const reqs = ['css.analysis.sibling', 'css.scope.mark'];
	if (famName === 'dyn') reqs.push('css.analysis.type');
	if (out.applied.some((a) => nested.has(a.id) && a.props.some((q) => ruleProps.includes(q)))) reqs.push('css.scope.own-elements');
	if (out.warnings > 0) reqs.push('css.unused.warning');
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

const CHILD = `<script>\n\tlet { children } = $props();\n</script>\n\n{@render children?.()}\n`;

function testSrc(name, famName, reqs, out, props) {
	const expected = out.applied.map((a) => ({ scoped: a.scoped, props: a.props }));
	return `// Generated by tools/gen-lean-style-ext-tests.js from the Lean model of the sibling search
// (formal/lean/SvelteStyle/ExtSiblings.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** For each element of the target in document order: whether it bears the scope, and the
 *  properties that the effective rules of the component give it (\`svelte-model css-full\`). */
const expected = ${JSON.stringify(expected)};
const PROPS = ${JSON.stringify(Object.fromEntries(props))};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`Selectors with + and ~ on a template with blocks${famName === 'dyn' ? ' and svelte:element' : famName === 'comp' ? ' and components that render their children once' : ''}: the selector analysis keeps every selector that matches (prune_sound_sib, Annex D.8) and agrees with the Lean model on which elements bear the scope and which rules apply, observed with computed styles (client and hydrate only: server rendering has no computed styles)`)},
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
		while (made < PER_FAMILY && tries < PER_FAMILY * 50) {
			tries++;
			const tmpl = randNodes(fam.depth, fam.opts, int(2, 4), false);
			let has = { comp: false, dyn: false, block: false };
			walk(tmpl, (n) => {
				if (n.t === 'comp') has.comp = true;
				if (n.t === 'dyn') has.dyn = true;
				if (n.t === 'if' || n.t === 'each' || n.t === 'key') has.block = true;
			});
			if (!has.block || (fam.opts.comp && !has.comp) || (fam.opts.dyn && !has.dyn)) continue;
			const groups = siblingGroups(tmpl);
			if (!groups.some((g) => g.length >= 2)) continue;
			const rules = randSheet(groups);
			nextId = 1;
			nextSel = 1;
			nestedIds = new Set();
			const template = [...tmpl.map((n) => nodeJson(n)), { el: { id: nextId++, tag: 'i', attrs: [{ attr: { name: 'class', v: { text: { s: 'probe' } } } }], kids: [] } }];
			programs.push({ famName, tmpl, rules, nested: nestedIds, input: { template, sheet: sheetJson(rules) }, name: `${famName}-${String(made).padStart(3, '0')}` });
			made++;
		}
	}
	const [cmd, ...cmdArgs] = args.model.split(' ');
	const raw = execFileSync(cmd, [...cmdArgs, 'css-full'], { cwd: LEAN, input: JSON.stringify(programs.map((p) => p.input)), maxBuffer: 1 << 28 }).toString();
	const outs = JSON.parse(raw);
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-style-ext-')) : args.out;
	if (!args.check) fs.rmSync(outDir, { recursive: true, force: true });
	fs.mkdirSync(outDir, { recursive: true });
	programs.forEach((p, i) => {
		const out = outs[i];
		if (out.error) throw new Error(`${p.name}: ${out.error}`);
		if (out.errors && out.errors.length) throw new Error(`${p.name}: early errors ${out.errors}`);
		const dir = path.join(outDir, p.name);
		fs.mkdirSync(dir, { recursive: true });
		fs.writeFileSync(path.join(dir, 'main.svelte'), mainSrc(p.tmpl, p.rules));
		let hasComp = false;
		walk(p.tmpl, (n) => (hasComp ||= n.t === 'comp'));
		if (hasComp) fs.writeFileSync(path.join(dir, 'Child.svelte'), CHILD);
		fs.writeFileSync(path.join(dir, 'test.js'), testSrc(p.name, p.famName, chooseReqs(p.famName, out, p.nested, p.rules.map((r) => r.prop[0])), out, p.rules.map((r) => r.prop)));
	});
	if (args.check) {
		const diff = (a, b) => {
			const fa = fs.readdirSync(a, { recursive: true }).sort();
			const fb = fs.existsSync(b) ? fs.readdirSync(b, { recursive: true }).sort() : [];
			if (JSON.stringify(fa) !== JSON.stringify(fb)) return true;
			return fa.some((f) => fs.statSync(path.join(a, f)).isFile() && fs.readFileSync(path.join(a, f), 'utf8') !== fs.readFileSync(path.join(b, f), 'utf8'));
		};
		if (diff(outDir, args.out)) {
			console.error('tests/suite/90-formal-style-ext is out of date: run node tools/gen-lean-style-ext-tests.js');
			process.exit(1);
		}
		console.log('up to date');
	} else {
		console.log(`wrote ${programs.length} tests to ${path.relative(ROOT, outDir)}`);
	}
}

main();
