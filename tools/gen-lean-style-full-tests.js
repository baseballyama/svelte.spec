#!/usr/bin/env node
/**
 * Generator of conformance tests from the Lean model of styling as the specification now states
 * it (Annex D.8, spec/93-annex-d-formal/08-style.md; formal/lean/SvelteStyle/Full*.lean).
 *
 *   node tools/gen-lean-style-full-tests.js [--out DIR] [--model "CMD ..."] [--check]
 *
 * The families, enumerated deterministically:
 *
 * - `errors-NNN`: style sheets built from complex selectors around bare and functional
 *   `:global`, leading combinators, the nesting selector and type selectors after `:global(...)`,
 *   alone or in two-entry lists, at the top level or nested in a rule, with a declaration or a
 *   nested rule in the block. The model (`svelte-model css-full`, field `errors`, the early errors
 *   of sec-style-early-errors-list) decides whether the component is rejected; a test is written
 *   when it gives no error (`compile`) or errors of one code only (`compile-error`).
 * - `corrections-NNN`: components for the corrections of chapter 17 that the first model did not
 *   have: components in NestedSiblings (sec-possibleelementsiblings), the falsy values of step 3.a
 *   of Gather (sec-possibleattributevalues) for an unknown left operand and for literals (`0`,
 *   `false`, `0n`, `''`, given to the model as typed literals, `literals` of `css-full`). For every element of the target in document order, the test
 *   checks which properties apply (computed styles) and whether the element bears the scope (a
 *   `.probe` rule applies when the class `probe` is added), as `css-full` computes them with
 *   `pruneFix` and `effectiveFix`.
 * - `escapes-NNN`: attribute selectors whose value is written with escapes, in a string or as an
 *   identifier (css.analysis.attribute-value-escapes): the model gets the value as it is written
 *   (`rawValues` of `css-full`) and compares it with its escapes replaced; checked like
 *   `corrections`.
 * - `keyframes-NNN`: keyframes at-rules, with comments and `-global-` in their preludes and inside a
 *   global block, one with an uppercase name, and `animation-name` declarations with `!important`, comments and lists
 *   (sec-css-keyframes-effective). The model (`keyframes` of `css-full`) gives the effective name
 *   of every at-rule and the names of every declaration; the test compares them with the rules in
 *   the document and with computed styles, reading the scoped name of a local keyframes name from
 *   an element whose `animation-name` is that name alone.
 *
 * - `scope-root-global`: step 2.c.iii of ScopeComplexSelector (sec-scopecomplexselector): whether
 *   the effective rule of `:root:global(.x):has(p)` applies to the document element with class
 *   `x` (`rootProps` of `css-full`).
 *
 * `--model` defaults to formal/lean/.lake/build/bin/svelte-model (run from formal/lean). `--check`
 * generates into a temporary directory and compares with the existing tests instead of writing
 * them.
 */
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal', 'lean');
const SUITE_DIR = path.join(ROOT, 'tests', 'suite', '90-formal-style-full');

const { values: args } = parseArgs({
	options: {
		out: { type: 'string', default: SUITE_DIR },
		model: { type: 'string', default: path.join(LEAN, '.lake', 'build', 'bin', 'svelte-model') },
		check: { type: 'boolean', default: false }
	}
});

// ---------------------------------------------------------------------------------------------
// Selectors: a complex selector is a list of relative selectors { comb, sels }; a simple selector
// is { t: 'type' | 'cls' | 'global' | 'nest' | 'pc', name?, args? } (args: complex selectors).

const COMB_TEXT = { desc: ' ', child: ' > ', next: ' + ', sub: ' ~ ' };

function simpleText(s) {
	switch (s.t) {
		case 'type':
			return s.name;
		case 'cls':
			return '.' + s.name;
		case 'nest':
			return '&';
		case 'global':
			return s.args ? `:global(${s.args.map(cxText).join(', ')})` : ':global';
		case 'pc':
			return `:${s.name}(${s.args.map(cxText).join(', ')})`;
		case 'attr':
			return `[${s.name}=${s.raw ?? `"${s.val}"`}]`;
		case 'root':
			return ':root';
	}
}
function cxText(rels) {
	return rels
		.map((r, i) => (r.comb ? (i === 0 ? COMB_TEXT[r.comb].trimStart() : COMB_TEXT[r.comb]) : i === 0 ? '' : ' ') + r.sels.map(simpleText).join(''))
		.join('');
}

let nextSel;
function simpleJson(s) {
	switch (s.t) {
		case 'type':
			return { type: { name: s.name, ns: null } };
		case 'cls':
			return { cls: { name: s.name } };
		case 'nest':
			return 'nest';
		case 'global':
			return { pc: { name: 'global', args: s.args ? s.args.map(cxJson) : null } };
		case 'pc':
			return { pc: { name: s.name, args: s.args.map(cxJson) } };
		case 'attr':
			return { attr: { name: s.name, m: 'eq', val: s.val, flags: '' } };
		case 'root':
			return { pc: { name: 'root', args: null } };
	}
}
function cxJson(rels) {
	return { id: nextSel++, rels: rels.map((r) => ({ id: nextSel++, comb: r.comb ?? null, sels: r.sels.map(simpleJson) })) };
}

const T = (name) => ({ t: 'type', name });
const C = (name) => ({ t: 'cls', name });
const G = (args) => ({ t: 'global', args });
const R = (sels, comb) => ({ comb, sels });

// ---------------------------------------------------------------------------------------------
// Family `errors`

/** Complex selectors around the early errors of sec-style-early-errors-list. */
const PIECES = [
	[R([T('p')])],
	[R([C('y')])],
	[R([C('x')]), R([G()], 'desc')],
	[R([G()])],
	[R([G()]), R([C('x')], 'desc')],
	[R([C('x'), G()])],
	[R([G(), C('x')])],
	[R([C('x')]), R([G()], 'child')],
	[R([T('p')], 'child')],
	[R([G([[R([C('a')])]])]), R([C('b')], 'desc')],
	[R([C('a')]), R([G([[R([C('b')])]])], 'desc'), R([C('c')], 'desc')],
	[R([C('a')]), R([G([[R([C('b')])]])], 'desc'), R([G([[R([C('c')])]])], 'desc')],
	[R([C('foo'), G([[R([T('div')])]])])],
	[R([G([[R([C('a')])]]), T('p')])],
	[R([{ t: 'nest' }]), R([T('p')], 'desc')],
	[R([G([[R([{ t: 'nest' }])]])])],
	[R([T('p')]), R([{ t: 'pc', name: 'is', args: [[R([T('b')], 'child')]] }], 'desc')],
	[R([T('div')]), R([G()], 'desc'), R([T('p')], 'desc')]
];
/** The pieces combined in two-entry selector lists. */
const PAIR_PIECES = [0, 1, 2, 3, 4];

const DECL = { t: 'decl' };
const NESTED = { t: 'nested' };

/** A rule: { list, block, parent } with block DECL or NESTED and parent true when the rule is
 *  nested in `div { ... }`. */
function errorPrograms() {
	const out = [];
	for (const parent of [false, true])
		for (const block of [DECL, NESTED]) for (const p of PIECES) out.push({ list: [p], block, parent });
	for (const a of PAIR_PIECES) for (const b of PAIR_PIECES) if (a !== b) out.push({ list: [PIECES[a], PIECES[b]], block: NESTED, parent: false });
	return out;
}

function errorSheetJson(prog) {
	nextSel = 1;
	const inner = prog.block === DECL ? [{ decl: { prop: 'color', value: 'red' } }] : [{ rule: { sel: [cxJson([R([T('z')])])], block: [{ decl: { prop: 'color', value: 'red' } }] } }];
	const rule = { rule: { sel: prog.list.map(cxJson), block: inner } };
	if (!prog.parent) return [rule];
	return [{ rule: { sel: [cxJson([R([T('div')])])], block: [rule] } }];
}

function errorSheetText(prog) {
	const inner = prog.block === DECL ? 'color: red;' : 'z { color: red; }';
	const rule = `${prog.list.map(cxText).join(', ')} { ${inner} }`;
	return prog.parent ? `div { ${rule} }` : rule;
}

const ERROR_REQ = {
	css_global_block_invalid_modifier_start: 'css.global-block.modifier-start',
	css_global_block_invalid_modifier: 'css.global-block.modifier',
	css_global_block_invalid_combinator: 'css.global-block.combinator',
	css_global_block_invalid_declaration: 'css.global-block.declaration',
	css_global_block_invalid_placement: 'css.global-block.placement',
	css_global_invalid_placement: 'css.global.placement',
	css_global_invalid_selector_list: 'css.global.selector-list',
	css_global_invalid_selector: 'css.global.selector',
	css_nesting_selector_invalid_placement: 'css.nesting.placement',
	css_selector_invalid: 'css.selector.leading-combinator',
	css_type_selector_invalid_placement: 'css.global.type-after'
};

function errorReqs(prog, code) {
	if (code === 'css_global_block_invalid_list') {
		const lone = prog.list.some((c) => c.length === 1 && c[0].sels.length === 1 && c[0].sels[0].t === 'global' && !c[0].sels[0].args);
		return [lone ? 'css.global-block.list' : 'css.global-block.list-mixed'];
	}
	return [ERROR_REQ[code]];
}

/** The requirements that a sheet without an early error checks: it is accepted
 *  (css.syntax.accept), and no rule of sec-style-early-errors-list for the constructs it contains
 *  applies. */
function noErrorReqs(prog) {
	const reqs = new Set(['css.syntax.accept']);
	const walk = (rels, top) =>
		rels.forEach((r, i) => {
			if (i === 0 && r.comb) reqs.add('css.selector.leading-combinator');
			for (const s of r.sels) {
				if (s.t === 'global' && !s.args) {
					if (top) for (const id of ['css.global-block.modifier-start', 'css.global-block.modifier', 'css.global-block.combinator', 'css.global-block.declaration', 'css.global-block.placement']) reqs.add(id);
					if (top && prog.list.length > 1) for (const id of ['css.global-block.list', 'css.global-block.list-mixed']) reqs.add(id);
					if (top && prog.parent) reqs.add('css.global-block.nested-modifier-start');
				}
				if (s.t === 'global' && s.args) {
					for (const id of ['css.global.placement', 'css.global.selector-list', 'css.global.selector', 'css.global.type-after']) reqs.add(id);
					s.args.forEach((a) => walk(a, false));
				}
				if (s.t === 'nest') reqs.add('css.nesting.placement');
				if (s.t === 'pc') s.args.forEach((a) => walk(a, false));
			}
		});
	prog.list.forEach((c) => walk(c, true));
	return [...reqs];
}

function errorTestSrc(prog, codes) {
	const distinct = [...new Set(codes)];
	const head = `// Generated by tools/gen-lean-style-full-tests.js from the Lean model of styling
// (formal/lean/SvelteStyle/FullErrors.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

`;
	if (distinct.length === 0)
		return (
			head +
			`export default defineTest({
	spec: ${JSON.stringify(noErrorReqs(prog))},
	description: ${JSON.stringify(`The style sheet \`${errorSheetText(prog)}\` has no early error of sec-style-early-errors-list (\`svelte-model css-full\`): the component compiles`)},
	kind: 'compile'
});
`
		);
	return (
		head +
		`export default defineTest({
	spec: ${JSON.stringify(errorReqs(prog, distinct[0]))},
	description: ${JSON.stringify(`The style sheet \`${errorSheetText(prog)}\` is rejected with ${distinct[0]} (\`svelte-model css-full\`, sec-style-early-errors-list)`)},
	kind: 'compile-error',
	error: { code: ${JSON.stringify(distinct[0])} }
});
`
	);
}

function errorMainSrc(prog) {
	return `<div class="x y"><p class="a b c">t</p></div>\n\n<style>\n\t${errorSheetText(prog)}\n</style>\n`;
}

// ---------------------------------------------------------------------------------------------
// Family `corrections`
//
// Nodes: { t: 'el', tag, attrs, kids } | { t: 'if', body } | { t: 'each', body } | { t: 'comp', kids }
//      | { t: 'text' }; attributes: { t: 'text', name, value } | { t: 'falsy', name, op, left }
//      (`name={(u && 'x') OP 'y'}` with `u` initialised to `left`) | { t: 'lit', name, lit }
//      (`name={LIT && 'x'}` with a falsy literal LIT).

const PROBE = 'outline-style';
const PROPS = ['border-top-style', 'border-right-style', 'border-bottom-style', 'border-left-style', 'column-rule-style'];

const el = (tag, kids = [{ t: 'text' }], attrs = []) => ({ t: 'el', tag, attrs, kids });

/** The JS value, its source text and its ToString of the left operand of a falsy test. */
const FALSY = { zero: ['0', '0'], false: ['false', 'false'], nan: ['NaN', 'NaN'], empty: ["''", ''] };

/** The falsy literals of step 3.a: source text, the model's typed value (`JsPrim`), ToString. */
const LITS = {
	zero: ['0', { num: { s: '0' } }, '0'],
	false: ['false', { bool: { b: false } }, 'false'],
	bigzero: ['0n', { big: { s: '0' } }, '0'],
	empty: ["''", { str: { s: '' } }, '']
};

/** The value of `(left && 'x') op 'y'` in the concrete render (ToString). */
function falsyValue(op, left) {
	const s = FALSY[left][1];
	return op === '&&' ? s : 'y';
}

function correctionPrograms() {
	const sib = (comb, a, b) => [R([T(a)]), R([T(b)], comb)];
	const progs = [];
	// components in NestedSiblings (sec-possibleelementsiblings, css.analysis.child-component)
	const compCases = [
		[[{ t: 'if', body: [{ t: 'comp', kids: [el('i')] }] }, el('p')], ['next', 'sub']],
		[[{ t: 'each', body: [{ t: 'comp', kids: [el('i')] }] }, el('p')], ['next', 'sub']],
		[[{ t: 'comp', kids: [{ t: 'comp', kids: [el('i')] }] }, el('p')], ['next', 'sub']],
		[[el('div', [{ t: 'if', body: [{ t: 'comp', kids: [el('i'), el('b')] }] }, el('p')])], ['next', 'sub']],
		[[el('p'), { t: 'if', body: [{ t: 'comp', kids: [el('i')] }] }], ['next', 'sub']]
	];
	for (const [tmpl, combs] of compCases) {
		const rules = [];
		combs.forEach((comb, k) => {
			rules.push({ sel: [sib(comb, 'i', 'p')], prop: PROPS[2 * k] });
			rules.push({ sel: [sib(comb, 'p', 'i')], prop: PROPS[2 * k + 1] });
		});
		progs.push({ kind: 'siblings', tmpl, rules, reqs: ['css.analysis.sibling', 'sec-possibleelementsiblings', 'css.unused.warning'] });
	}
	// the falsy values of step 3.a of Gather (css.analysis.attribute-values-falsy)
	for (const op of ['&&', '||'])
		for (const left of Object.keys(FALSY)) {
			const tmpl = [el('p', [{ t: 'text' }], [{ t: 'falsy', name: 'title', op, left }])];
			const rules = ['0', 'false', 'NaN', 'y'].map((v, k) => ({ sel: [[R([T('p'), { t: 'attr', name: 'title', val: v }])]], prop: PROPS[k] }));
			progs.push({ kind: 'falsy', tmpl, rules, reqs: ['css.analysis.attribute-values-falsy', 'css.analysis.attribute', 'css.unused.warning'] });
		}
	// falsy literals as the left operand (steps 1 and 3.a of Gather)
	for (const lit of Object.keys(LITS)) {
		const tmpl = [el('p', [{ t: 'text' }], [{ t: 'lit', name: 'title', lit }])];
		const rules = ['0', 'false', '', 'x'].map((v, k) => ({ sel: [[R([T('p'), { t: 'attr', name: 'title', val: v }])]], prop: PROPS[k] }));
		progs.push({ kind: 'literal', tmpl, rules, reqs: ['css.analysis.attribute-values-falsy', 'css.analysis.attribute', 'css.unused.warning'] });
	}
	return progs;
}

/** Attribute selectors with escapes: the values of the elements, and for each rule the value as
 *  written (`q`: the quote, or '' for an identifier). */
const ESCAPES = [
	[['a'], [["'", '\\61'], ["'", '\\62']]],
	[['a'], [['', '\\61'], ['', '\\000061']]],
	[['ab', 'a b'], [["'", '\\61 b'], ["'", '\\61  b']]],
	[['e:f', 'ef'], [['', 'e\\:f'], ["'", 'e\\:f']]],
	[['x', '\\\\x'], [["'", '\\x'], ["'", '\\78']]],
	[['a', '61'], [["'", '61'], ["'", 'a']]]
];

function escapePrograms() {
	return ESCAPES.map(([values, sels]) => ({
		kind: 'escapes',
		tmpl: values.map((v) => el('p', [{ t: 'text' }], [{ t: 'text', name: 'title', value: v }])),
		rules: sels.map(([q, val], k) => ({ sel: [[R([T('p'), { t: 'attr', name: 'title', val, raw: q + val + q }])]], prop: PROPS[k] })),
		reqs: ['css.analysis.attribute-value-escapes', 'css.analysis.attribute', 'css.unused.warning']
	}));
}

function attrJson(a) {
	if (a.t === 'text') return { attr: { name: a.name, v: { text: { s: a.value } } } };
	if (a.t === 'lit') {
		const g = { and_: { a: { lit: { s: `%${a.lit}` } }, b: { lit: { s: 'x' } } } };
		return { attr: { name: a.name, v: { chunks: { cs: [{ expr: { g, rt: LITS[a.lit][2] } }] } } } };
	}
	const inner = { and_: { a: 'other', b: { lit: { s: 'x' } } } };
	const g = a.op === '&&' ? { and_: { a: inner, b: { lit: { s: 'y' } } } } : { or_: { a: inner, b: { lit: { s: 'y' } } } };
	return { attr: { name: a.name, v: { chunks: { cs: [{ expr: { g, rt: falsyValue(a.op, a.left) } }] } } } };
}

let nextId;
function nodeJson(n) {
	switch (n.t) {
		case 'el':
			return { el: { id: nextId++, tag: n.tag, attrs: n.attrs.map(attrJson), kids: n.kids.map(nodeJson) } };
		case 'if':
			return { cond: { frags: [n.body.map(nodeJson), null], pick: 0 } };
		case 'each':
			return { each: { body: n.body.map(nodeJson), alt: null, count: 1 } };
		case 'comp':
			return { comp: { kids: n.kids.map(nodeJson) } };
		case 'text':
			return 'text';
	}
}

function attrSrc(a) {
	if (a.t === 'text') return ` ${a.name}="${a.value}"`;
	if (a.t === 'lit') return ` ${a.name}={${LITS[a.lit][0]} && 'x'}`;
	return ` ${a.name}={(u && 'x') ${a.op} 'y'}`;
}

function nodeSrc(n) {
	switch (n.t) {
		case 'el':
			return `<${n.tag}${n.attrs.map(attrSrc).join('')}>${n.kids.map(nodeSrc).join('')}</${n.tag}>`;
		case 'if':
			return `{#if on}${n.body.map(nodeSrc).join('')}{/if}`;
		case 'each':
			return `{#each [1] as _}${n.body.map(nodeSrc).join('')}{/each}`;
		case 'comp':
			return `<Child>${n.kids.map(nodeSrc).join('')}</Child>`;
		case 'text':
			return 't';
	}
}

function walk(nodes, f) {
	for (const n of nodes) {
		f(n);
		if (n.kids) walk(n.kids, f);
		if (n.body) walk(n.body, f);
	}
}

function corrSheetJson(rules) {
	nextSel = 1;
	return [
		...rules.map((r) => ({ rule: { sel: r.sel.map(cxJson), block: [{ decl: { prop: r.prop, value: 'dotted' } }] } })),
		{ rule: { sel: [cxJson([R([C('probe')])])], block: [{ decl: { prop: PROBE, value: 'dotted' } }] } }
	];
}

function corrSheetText(rules) {
	return rules.map((r) => `\t${r.sel.map(cxText).join(', ')} {\n\t\t${r.prop}: dotted;\n\t}\n`).join('') + `\t.probe {\n\t\t${PROBE}: dotted;\n\t}\n`;
}

function corrMainSrc(prog) {
	let hasComp = false;
	let falsy = null;
	walk(prog.tmpl, (n) => {
		hasComp ||= n.t === 'comp';
		for (const a of n.attrs ?? []) if (a.t === 'falsy') falsy = a;
	});
	const script =
		prog.kind === 'literal' || prog.kind === 'escapes'
			? ''
			: `<script>\n` +
				(hasComp ? "\timport Child from './Child.svelte';\n" : '') +
				(falsy ? `\tlet u = $state(${FALSY[falsy.left][0]});\n` : '\tlet on = $state(true);\n') +
				`</script>\n\n`;
	return script + prog.tmpl.map(nodeSrc).join('') + `<i class="probe"></i>\n\n<style>\n${corrSheetText(prog.rules)}</style>\n`;
}

const CHILD = `<script>\n\tlet { children } = $props();\n</script>\n\n{@render children?.()}\n`;

function corrTestSrc(prog, out) {
	const expected = out.applied.map((a) => ({ scoped: a.scoped, props: a.props }));
	const props = [...new Set(prog.rules.map((r) => r.prop))];
	const what =
		prog.kind === 'siblings'
			? 'components inside blocks and component children are scanned by NestedSiblings (sec-possibleelementsiblings), so sibling selectors that can match are kept'
			: prog.kind === 'escapes'
				? 'the value of an attribute selector is compared with its escapes replaced'
				: prog.kind === 'literal'
					? 'Gather keeps the value of a falsy literal left operand of `&&` (steps 1 and 3.a of sec-possibleattributevalues), so attribute selectors that can match are kept'
					: 'Gather keeps the falsy values of an unknown left operand of `&&` (step 3.a of sec-possibleattributevalues), so attribute selectors that can match are kept';
	return `// Generated by tools/gen-lean-style-full-tests.js from the Lean model of styling
// (formal/lean/SvelteStyle/FullAnalysis.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** For each element of the target in document order: whether it bears the scope, and the
 *  properties that the effective rules of the component give it (\`svelte-model css-full\`). */
const expected = ${JSON.stringify(expected)};
const PROPS = ${JSON.stringify(props)};

export default defineTest({
	spec: ${JSON.stringify(prog.reqs)},
	description: ${JSON.stringify(`Selector analysis agrees with the Lean model as the specification now states it: ${what}; observed with computed styles (client and hydrate only: server rendering has no computed styles)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	warnings: ${JSON.stringify(Array(out.warnings).fill('css_unused_selector'))},

	test({ target, assert, window }) {
		const els = [...target.querySelectorAll('*')];
		assert.equal(els.length, expected.length, 'number of elements');
		els.forEach((el, k) => {
			const cs = window.getComputedStyle(el);
			for (const p of PROPS) {
				assert.equal(cs.getPropertyValue(p) === 'dotted', expected[k].props.includes(p), \`element \${k} (\${el.localName}): \${p}\`);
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

// ---------------------------------------------------------------------------------------------
// Family `keyframes`: { rules: [{ prelude, inGlobal }], values }

const KF = (prelude, inGlobal = false, name = 'keyframes') => ({ prelude, inGlobal, name });
const KF_K = [KF('k')];
const KF_PROGRAMS = [
	// delimiters: white space, commas and names that contain the local name
	{ rules: KF_K, values: ['k', 'other, k', 'k,k', 'kk, k-k, k', 'other'] },
	// `!important` after white space, comments that white space separates from the name
	{ rules: KF_K, values: ['k !important', 'other, k !important', '/* x */ k', 'k /* x */'] },
	{ rules: KF_K, values: ['k!important'] },
	{ rules: KF_K, values: ['other, k!important'] },
	{ rules: KF_K, values: ['k/* x */'] },
	{ rules: KF_K, values: ['/* x */k'] },
	{ rules: KF_K, values: ['/* a; b */ k'] },
	{ rules: KF_K, values: ['other/* k */, k'] },
	// preludes
	{ rules: [KF('/* c */ k')], values: ['k'] },
	{ rules: [KF('k /* c */')], values: ['k'] },
	{ rules: [KF('/* c */ -global-k')], values: ['k'] },
	{ rules: [KF('-global-k')], values: ['k', 'k !important'] },
	// global blocks
	{ rules: [KF('k', true)], values: ['k', 'other, k'] },
	{ rules: [KF('-global-k', true), KF('m')], values: ['k', 'm, k'] },
	{ rules: [KF('k', true), KF('k')], values: ['k', 'other, k'] },
	// at-rule names are ASCII case-insensitive
	{ rules: [KF('k', false, 'KEYFRAMES')], values: ['k'] }
];

function keyframesInput(p) {
	nextSel = 1;
	const at = (r) => ({ at: { name: r.name, prelude: r.prelude, block: [] } });
	return {
		template: [],
		sheet: [
			...p.rules.map((r) => (r.inGlobal ? { rule: { sel: [cxJson([R([G()])])], block: [at(r)] } } : at(r))),
			...p.values.map((v, i) => ({ rule: { sel: [cxJson([R([C(`v${i}`)])])], block: [{ decl: { prop: 'animation-name', value: v } }] } }))
		]
	};
}

function keyframesMainSrc(p, local) {
	const at = (r) => `@${r.name} ${r.prelude} { from { opacity: 0; } }`;
	return (
		p.values.map((_, i) => `<p class="v${i}">t</p>\n`).join('') +
		local.map((n) => `<i class="ref-${n}">t</i>\n`).join('') +
		`\n<style>\n` +
		p.rules.map((r) => (r.inGlobal ? `\t:global {\n\t\t${at(r)}\n\t}\n` : `\t${at(r)}\n`)).join('') +
		p.values.map((v, i) => `\t.v${i} { animation-name: ${v}; }\n`).join('') +
		local.map((n) => `\t.ref-${n} { animation-name: ${n}; }\n`).join('') +
		`</style>\n`
	);
}

function keyframesTestSrc(p, kf) {
	const PREFIX = 'svelte-S-'; // the scoped keyframes names of the model
	const name = (n) => (n.startsWith(PREFIX) ? { scoped: n.slice(PREFIX.length) } : { written: n });
	const important = (v, ts) => (/!\s*important$/.test(v) ? ts.slice(0, -1) : ts);
	const names = kf.names.map(name);
	const values = kf.animations.map((ts, i) => important(p.values[i], ts).map(name));
	const reqs = new Set();
	if (values.flat().some((n) => n.scoped)) reqs.add('css.keyframes.reference');
	if (names.some((n) => n.scoped)) reqs.add('css.keyframes.scoped');
	if (p.rules.some((r) => r.name !== 'keyframes')) reqs.add('css.keyframes.vendor');
	if (p.rules.some((r) => r.prelude.includes('-global-'))) reqs.add('css.keyframes.global-prefix');
	if (p.rules.some((r) => r.inGlobal && !r.prelude.includes('-global-'))) reqs.add('css.keyframes.global-block');
	if (values.flat().some((n) => n.written)) reqs.add('css.keyframes.unknown');
	return `// Generated by tools/gen-lean-style-full-tests.js from the Lean model of styling
// (formal/lean/SvelteStyle/FullSheet.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The effective names of the keyframes at-rules, and the names in the value of the
 *  \`animation-name\` declaration of each \`.vN\` (\`svelte-model css-full\`, field \`keyframes\`):
 *  a name as written, or the scoped keyframes name of a local name.
 *  @type {Array<{ written?: string, scoped?: string }>} */
const names = ${JSON.stringify(names)};
/** @type {Array<Array<{ written?: string, scoped?: string }>>} */
const values = ${JSON.stringify(values)};
const local = ${JSON.stringify(kf.local)};

export default defineTest({
	spec: ${JSON.stringify([...reqs])},
	description: ${JSON.stringify(`Keyframes ${p.rules.map((r) => `\`${r.inGlobal ? ':global { ' : ''}@${r.name} ${r.prelude}${r.inGlobal ? ' }' : ''}\``).join(' and ')} with the animation-name values ${p.values.map((v) => `\`${v}\``).join(', ')}: the names of the at-rules and of the references agree with the Lean model (sec-css-keyframes-effective)`)},
	kind: 'runtime',

	test({ target, assert, window, document }) {
		const bare = (/** @type {string} */ s) => s.replace(/\\/\\*.*?\\*\\//g, ' ').trim();
		const computed = (/** @type {string} */ sel) =>
			bare(window.getComputedStyle(/** @type {Element} */ (target.querySelector(sel))).animationName)
				.split(',')
				.map((n) => n.trim());
		/** @type {Record<string, string>} */
		const scoped = {};
		for (const n of local) {
			scoped[n] = computed(\`.ref-\${n}\`)[0];
			assert.notEqual(scoped[n], n, \`the scoped name of \${n}\`);
		}
		const text = (/** @type {{ written?: string, scoped?: string }} */ n) => (n.scoped ? scoped[n.scoped] : n.written);
		values.forEach((v, i) => assert.deepEqual(computed(\`.v\${i}\`), v.map(text), \`.v\${i}\`));
		/** @type {string[]} */
		const found = [];
		const collect = (/** @type {any} */ rules) => {
			for (const rule of rules) {
				if (rule.type === 7) found.push(bare(rule.name));
				else if (rule.cssRules) collect(rule.cssRules);
			}
		};
		for (const sheet of document.styleSheets) collect(/** @type {any} */ (sheet).cssRules);
		for (const n of names) assert.ok(found.includes(/** @type {string} */ (text(n))), \`\${text(n)} is not one of \${JSON.stringify(found)}\`);
		for (const n of local) assert.ok(names.some((m) => m.written === n) || !found.includes(n), \`\${n} is not renamed\`);
	}
});
`;
}

// ---------------------------------------------------------------------------------------------
// Step 2.c.iii of ScopeComplexSelector: a hand-written program whose expectation is the
// effective selector of `css-full`; the test observes whether the rule applies to the document
// element when it has the class `x`.

function rootProgram() {
	nextSel = 1;
	nextId = 1;
	const sel = [[R([{ t: 'root' }, G([[R([C('x')])]]), { t: 'pc', name: 'has', args: [[R([T('p')])]] }])]];
	return {
		input: {
			template: [nodeJson(el('p'))],
			sheet: [{ rule: { sel: sel.map(cxJson), block: [{ decl: { prop: 'border-top-style', value: 'dotted' } }] } }],
			rootClasses: ['x']
		},
		text: cxText(sel[0])
	};
}

function rootTestSrc(out) {
	// whether the effective rules match the document element with the class `x` (`rootProps`)
	const applies = out.rootProps.includes('border-top-style');
	return `// Generated by tools/gen-lean-style-full-tests.js from the Lean model of styling
// (formal/lean/SvelteStyle/FullFix.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The effective selector of \`:root:global(.x):has(p)\` (\`svelte-model css-full\`, with \`S\` for
 *  the scope class): ${JSON.stringify(out.effective)}. */
const applies = ${applies};

export default defineTest({
	spec: ["css.global.root", "css.global.fn-compound", "sec-scopecomplexselector"],
	description: "Step 2.c.iii of ScopeComplexSelector: in \`:root:global(.x):has(p)\` the compound with \`:root\` and \`:global(...)\` gets no scope class, so the rule applies to the document element with class x (client and hydrate only)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	warnings: ${JSON.stringify(Array(out.warnings).fill('css_unused_selector'))},

	test({ assert, window }) {
		const root = window.document.documentElement;
		root.classList.add('x');
		const v = window.getComputedStyle(root).getPropertyValue('border-top-style');
		root.classList.remove('x');
		assert.equal(v === 'dotted', applies);
	}
});
`;
}

// ---------------------------------------------------------------------------------------------

function main() {
	const errs = errorPrograms();
	const corr0 = correctionPrograms();
	const corrs = [...corr0, ...escapePrograms()];
	const root = rootProgram();
	const inputs = [
		...errs.map((p) => ({ template: [], sheet: errorSheetJson(p) })),
		...corrs.map((p) => {
			nextId = 1;
			const template = [...p.tmpl.map(nodeJson), { el: { id: nextId++, tag: 'i', attrs: [{ attr: { name: 'class', v: { text: { s: 'probe' } } } }], kids: [] } }];
			const literals = [];
			walk(p.tmpl, (n) => {
				for (const a of n.attrs ?? []) if (a.t === 'lit') literals.push([`%${a.lit}`, LITS[a.lit][1]]);
			});
			return { template, sheet: corrSheetJson(p.rules), ...(literals.length ? { literals } : {}), ...(p.kind === 'escapes' ? { rawValues: true } : {}) };
		}),
		root.input,
		...KF_PROGRAMS.map(keyframesInput)
	];
	const [cmd, ...cmdArgs] = args.model.split(' ');
	const raw = execFileSync(cmd, [...cmdArgs, 'css-full'], { cwd: LEAN, input: JSON.stringify(inputs), maxBuffer: 1 << 28 }).toString();
	const outs = JSON.parse(raw);
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-style-full-')) : args.out;
	if (!args.check) fs.rmSync(outDir, { recursive: true, force: true });
	fs.mkdirSync(outDir, { recursive: true });
	let n = 0;
	const write = (name, files) => {
		const dir = path.join(outDir, name);
		fs.mkdirSync(dir, { recursive: true });
		for (const [f, src] of Object.entries(files)) fs.writeFileSync(path.join(dir, f), src);
		n++;
	};
	let e = 0;
	errs.forEach((p, i) => {
		const out = outs[i];
		if (out.error) throw new Error(`errors ${i}: ${out.error}`);
		if (new Set(out.errors).size > 1) return;
		write(`errors-${String(e++).padStart(3, '0')}`, { 'main.svelte': errorMainSrc(p), 'test.js': errorTestSrc(p, out.errors) });
	});
	corrs.forEach((p, i) => {
		const out = outs[errs.length + i];
		if (out.error) throw new Error(`corrections ${i}: ${out.error}`);
		let hasComp = false;
		walk(p.tmpl, (x) => (hasComp ||= x.t === 'comp'));
		const name = i < corr0.length ? `corrections-${String(i).padStart(3, '0')}` : `escapes-${String(i - corr0.length).padStart(3, '0')}`;
		write(name, {
			'main.svelte': corrMainSrc(p),
			...(hasComp ? { 'Child.svelte': CHILD } : {}),
			'test.js': corrTestSrc(p, out)
		});
	});
	const rout = outs[errs.length + corrs.length];
	write('scope-root-global', {
		'main.svelte': `<p>t</p>\n\n<style>\n\t${root.text} {\n\t\tborder-top-style: dotted;\n\t}\n</style>\n`,
		'test.js': rootTestSrc(rout)
	});
	KF_PROGRAMS.forEach((p, i) => {
		const out = outs[errs.length + corrs.length + 1 + i];
		if (out.error) throw new Error(`keyframes ${i}: ${out.error}`);
		write(`keyframes-${String(i).padStart(3, '0')}`, {
			'main.svelte': keyframesMainSrc(p, out.keyframes.local),
			'test.js': keyframesTestSrc(p, out.keyframes)
		});
	});
	if (args.check) {
		const list = (d) => (fs.existsSync(d) ? fs.readdirSync(d, { recursive: true }).map(String).sort() : []);
		const fa = list(outDir);
		const fb = list(args.out);
		const differs =
			JSON.stringify(fa) !== JSON.stringify(fb) ||
			fa.some((f) => fs.statSync(path.join(outDir, f)).isFile() && fs.readFileSync(path.join(outDir, f), 'utf8') !== fs.readFileSync(path.join(args.out, f), 'utf8'));
		fs.rmSync(outDir, { recursive: true, force: true });
		if (differs) {
			console.error('tests/suite/90-formal-style-full is out of date: run node tools/gen-lean-style-full-tests.js');
			process.exit(1);
		}
		console.log('up to date');
	} else {
		console.log(`wrote ${n} tests to ${path.relative(ROOT, outDir)}`);
	}
}

main();
