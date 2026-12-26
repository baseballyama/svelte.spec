#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-06) for the content restrictions
 * (sec-content-restrictions, sec-text-early-errors) and the warnings for implicitly closed elements
 * (sec-implicitly-closed-elements), the work package 02-markup-06, from the Lean model of the static
 * semantics (formal/lean/SvelteStatic/Pkg02Markup06*.lean, Annex D): `svelte-model check-structure`
 * gives the diagnostics of `checkAll`, the function that the theorems of the package are about, with
 * the codes `node_invalid_placement`, `node_invalid_placement_ssr` and `element_implicitly_closed`, and
 * the warnings that HandleStartTag and HandleEndTag emit over the tags of the template (`closing`).
 *
 * The input is that of `check-codes`: the abstract syntax of the Lean front end and the answers of the
 * JavaScript oracles.
 *
 * A test expects the error of the component, or the multiset of all its warnings.
 *
 * The script also compares, for the cases and for TABLE (every pair of a parent and a child of the content
 * model table, directly, with elements, custom elements, a template or blocks between them, inside every
 * construct that ends the walk or does not; every text parent; and sequences of start tags, end tags
 * and blocks), the model with `compile` of the reference, and stops if they differ: in the codes, or in
 * the node that a diagnostic is about (its span; for `element_implicitly_closed`, whose range in the
 * reference ends at the content of the element, where the element begins; for the error, which the
 * reference throws at the first place, one of the places of the model). It stops too if `closing` gives
 * other warnings than `checkAll`.
 *
 * An end tag that would close a legacy `slot` element outside a shadow root, or a `title` element in
 * `svelte:head`, implicitly: the grammar accepts the source text, and `closing` gives the error
 * (html.autoclose.end-tag-error, `closing_error_iff`), which is compared with the reference too. The source
 * texts that the grammar rejects are left to tools/lean-packages/02-markup-01.js.
 *
 *   node tools/lean-packages/02-markup-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { compile } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { codesInput } from '../lean-check/codes.js';
import { declarations } from '../lean-check/unified.js';
import { rekey, run } from '../lean-check/unified-run.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-02-markup-06';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const FILENAME = 'main.svelte';
const check = process.argv.includes('--check');

const TEXT = 'html.text-placement';
const START = 'html.autoclose.warning-start';
const END = 'html.autoclose.warning-end';
const ANCESTOR = 'html.placement.ancestor';
const BLOCK = 'html.placement.block-warning';
const CUSTOM = 'html.placement.custom-elements';
const TEMPLATE = 'html.placement.template';
const NO_CHECK = 'html.template.no-placement-check';
const TOP = 'html.placement.top-level';
const BOUNDARY = 'html.placement.boundary';

const END_ERROR = 'html.autoclose.end-tag-error';
const END_AUTOCLOSED = 'html.autoclose.end-tag-error-autoclosed';

const INVALID = 'element_invalid_closing_tag';
const AUTOCLOSED = 'element_invalid_closing_tag_autoclosed';
/** The errors of HandleEndTag. */
const CLOSING = [INVALID, AUTOCLOSED];
const ERROR = 'node_invalid_placement';
const SSR = 'node_invalid_placement_ssr';
const CLOSED = 'element_implicitly_closed';

/** @typedef {{ name: string, spec: string[], what: string, source: string, expect: string | string[] }} Case */
/** @type {Case[]} */
const CASES = [];
/**
 * `expect` is what the case is for: the model must give it, or the script stops. 'error' is
 * node_invalid_placement, another string the code of the error, a list the warnings.
 * @param {string} name @param {string[]} spec @param {string} what @param {Case['expect']} expect @param {string} source
 */
const add = (name, spec, what, expect, source) => CASES.push({ name, spec, what, expect, source: `${source}\n` });
const times = (/** @type {number} */ n, /** @type {string} */ code) => Array(n).fill(code);
const CHILD = "<script>\n\timport Child from './Child.svelte';\n</script>\n\n";
const S = '<script>\n\tlet { s = 1 } = $props();\n</script>\n\n';

// ---- html.text-placement -------------------------------------------------------------------------
for (const p of ['table', 'tbody', 'thead', 'tfoot', 'tr', 'colgroup', 'head', 'html', 'frameset']) add(`text-${p}`, [TEXT], `A text directly in ${p}`, 'error', `<${p}>x</${p}>`);
add('text-tag', [TEXT], 'An expression tag directly in tr', 'error', `${S}<tr>{s}</tr>`);
add('text-block', [TEXT], 'A text in blocks in a table: the nearest enclosing regular element is the table, and the blocks make no difference', 'error', `${S}<table>{#if s}{#key s}x{/key}{/if}</table>`);
add('text-tag-block', [TEXT], 'An expression tag in an each block in a tbody', 'error', `${S}<tbody>{#each [s] as v}{v}{/each}</tbody>`);
add('text-boundary', [TEXT], 'A text in svelte:boundary in a table: it does not end the walk', 'error', '<table><svelte:boundary>x</svelte:boundary></table>');
add('text-nbsp', [TEXT], 'A no-break space is not one of the four white space characters', 'error', '<table>&nbsp;</table>');
add('text-form-feed', [TEXT], 'A form feed is not one of the four white space characters', 'error', '<table>&#12;</table>');
add('text-white-space', [TEXT], 'Space, tab, line feed and carriage return in the nine elements', [], ['table', 'tbody', 'thead', 'tfoot', 'tr', 'colgroup', 'head', 'html', 'frameset'].map((p) => `<${p}${p === 'html' ? ' lang="en"' : ''}> \t&#13;\n</${p}>`).join('\n'));
add('text-accepted', [TEXT, BOUNDARY], 'A text whose nearest enclosing regular element is another one, or that is behind a boundary', [], `${CHILD}<table><tbody><tr><td>x</td></tr></tbody></table>\n<table><Child>x</Child></table>\n<table><svelte:element this={'tr'}>x</svelte:element></table>\n<table>{#snippet g()}x{/snippet}</table>\n<table><template>x</template></table>\n<select>x</select>`);

// ---- html.placement.ancestor ---------------------------------------------------------------------
add('ancestor-form', [ANCESTOR], 'A form in a div in a form', 'error', '<form><div><form></form></div></form>');
add('ancestor-far', [ANCESTOR], 'An a element many elements away from an a element', 'error', '<a href="/"><b><i><u><s><a href="/x">x</a></s></u></i></b></a>');
add('ancestor-p', [ANCESTOR], 'A div in a span in a p', 'error', '<p><span><div></div></span></p>');
add('ancestor-dt', [ANCESTOR], 'A dd in a div in a dt', 'error', '<dt><div><dd></dd></div></dt>');
add('ancestor-heading', [ANCESTOR], 'An h6 in a span in an h1', 'error', '<h1><span><h6>x</h6></span></h1>');
add('ancestor-boundary', [ANCESTOR], 'svelte:boundary does not end the walk', 'error', '<button><svelte:boundary><b><button>x</button></b></svelte:boundary></button>');
add('ancestor-block-inside', [ANCESTOR, BLOCK], 'A block outside the offending element makes no difference', 'error', `${S}{#if s}<form><div><form></form></div></form>{/if}`);
add('ancestor-accepted', [ANCESTOR], 'Direct entries hold for children only, and dl resets dt and dd', [], '<ul><li><ul><li>x</li></ul></li></ul>\n<li><b><li>x</li></b></li>\n<dt><dl><dd>x</dd></dl></dt>\n<dd><dl><div><dt>x</dt></div></dl></dd>\n<table><tbody><tr><td><table><tbody><tr><td>x</td></tr></tbody></table></td></tr></tbody></table>');

// ---- html.placement.block-warning ----------------------------------------------------------------
for (const [k, a, z] of [['if', '{#if s}', '{/if}'], ['else', '{#if s}x{:else}', '{/if}'], ['each', '{#each [s] as v}', '{/each}'], ['await', '{#await s then v}', '{/await}'], ['key', '{#key s}', '{/key}']]) {
	add(`block-${k}`, [BLOCK], `A block (${k}) between a p and a div, and between a form and a form further outwards`, [SSR, SSR], `${S}<p>${a}<div></div>${z}</p>\n<form><b>${a}<i><form></form></i>${z}</b></form>`);
}
add('block-inner', [BLOCK, ANCESTOR], 'A block between the offending ancestor and the parent', [SSR], `${S}<form>{#if s}<div><form></form></div>{/if}</form>`);
add('block-parent-error', [BLOCK], 'The parent is offending without a block between, an ancestor behind a block', 'error', `${S}<p>{#if s}<table><div></div></table>{/if}</p>`);
add('block-two', [BLOCK, ANCESTOR], 'Two offending elements behind a block: a warning for each', [SSR, SSR], `${S}<a href="/">{#if s}<b><a href="/x">x</a></b>{/if}</a>\n<p><span>{#key s}<p></p>{/key}</span></p>`);
add('block-snippet', [BLOCK, BOUNDARY], 'A snippet block is not such a block: it ends the walk', [], '<p>{#snippet g()}<div></div>{/snippet}</p>');

// ---- html.placement.custom-elements --------------------------------------------------------------
add('custom-parent', [CUSTOM], 'Elements that are accepted nowhere else, in a custom element', [], '<x-a><td></td><tr></tr><li></li><head></head><tbody></tbody></x-a>');
add('custom-child', [CUSTOM], 'A custom element in elements that accept only some children', [], '<table><x-a></x-a><tbody><x-a></x-a><tr><x-a></x-a></tr></tbody></table>\n<p><b><x-a></x-a></b><x-a></x-a></p>\n<html lang="en"><x-a></x-a></html>\n<frameset><x-a></x-a></frameset>');
add('custom-reset', [CUSTOM], 'A custom element between dt or dd and dt or dd', [], '<dt><x-a><dd></dd></x-a></dt>\n<dd><x-a><div><dt></dt></div></x-a></dd>');
add('custom-no-reset', [CUSTOM], 'A custom element between a p and a div', 'error', '<p><x-a><div></div></x-a></p>');
add('custom-no-reset-a', [CUSTOM], 'A custom element between an a and an a', 'error', '<a href="/"><x-a><a href="/x">x</a></x-a></a>');
add('custom-no-reset-block', [CUSTOM, BLOCK], 'A custom element and a block between a form and a form', [SSR], `${S}<form><x-a>{#if s}<form></form>{/if}</x-a></form>`);

// ---- html.placement.template, html.template.no-placement-check -----------------------------------
add('template-children', [TEMPLATE, NO_CHECK], 'Table elements, a body and a text as children of a template', [], `${S}<template><td></td><tr></tr><caption></caption><col><body></body><html lang="en"></html>x{s}</template>\n<table><template><div></div><tr></tr>x</template></table>\n<template>{#if s}<td></td>{/if}</template>`);
add('template-ancestor', [TEMPLATE, NO_CHECK], 'The ancestor check still holds for a child of a template', 'error', '<p><template><div></div></template></p>');
add('template-grandchild', [TEMPLATE, NO_CHECK], 'Only the children of the template are exempt from the parent check', 'error', '<template><div><td></td></div></template>');

// ---- html.placement.top-level --------------------------------------------------------------------
add('top-level', [TOP], 'Elements without a nearest enclosing regular element', [], '<td></td>\n<tr></tr>\n<tbody></tbody>\n<caption>x</caption>\n<li></li>\n<dt></dt>\n<option>x</option>\n<col>');
add('top-level-blocks', [TOP], 'The same in blocks and svelte:boundary', [], `${S}{#if s}<td></td>{:else}<tr></tr>{/if}\n{#each [s] as v (v)}<tbody></tbody>{/each}\n{#key s}<li></li>{/key}\n{#await s}<dt></dt>{:then}<dd></dd>{:catch}<th></th>{/await}\n<svelte:boundary><td></td></svelte:boundary>`);

// ---- html.placement.boundary ---------------------------------------------------------------------
add('boundary', [BOUNDARY], 'A div in a component, svelte:element and a snippet block in a p; a td that has no enclosing regular element inside them', [], `${CHILD}<p><Child><div></div><td></td></Child></p>\n<p><svelte:element this={'b'}><div></div><td></td></svelte:element></p>\n<p>{#snippet g()}<div></div><td></td>{/snippet}</p>\n<form><b><Child>{#snippet h()}<i><form></form></i>{/snippet}</Child></b></form>`);
add('boundary-fragment', [BOUNDARY], 'svelte:fragment in a component in a p', [], `${CHILD}<p><Child><svelte:fragment slot="x"><div></div><td></td></svelte:fragment></Child></p>`);
add('boundary-fragment-inside', [BOUNDARY], 'Elements inside svelte:fragment are checked against each other', 'error', `${CHILD}<Child><svelte:fragment slot="x"><p><b><div></div></b></p></svelte:fragment></Child>`);
add('boundary-inside', [BOUNDARY], 'Elements inside a component are checked against each other', 'error', `${CHILD}<Child><p><b><div></div></b></p></Child>`);

// ---- html.autoclose.warning-start ----------------------------------------------------------------
const CLOSERS = {
	li: ['li'], dt: ['dt', 'dd'], dd: ['dt', 'dd'],
	p: 'address article aside blockquote div dl fieldset footer form h1 h2 h3 h4 h5 h6 header hgroup hr main menu nav ol p pre section table ul'.split(' '),
	rt: ['rt', 'rp'], rp: ['rt', 'rp'], optgroup: ['optgroup'], option: ['option', 'optgroup'],
	thead: ['tbody', 'tfoot'], tbody: ['tbody', 'tfoot'], tfoot: ['tbody'], tr: ['tr', 'tbody'], td: ['td', 'th', 'tr'], th: ['td', 'th', 'tr']
};
const HEADING = /^h[1-6]$/;
for (const [p, cs] of Object.entries(CLOSERS)) add(`start-${p}`, [START], `Each start tag that closes ${p}, at the top level`, times(cs.length, CLOSED), cs.map((c) => `<${p}>${c === 'hr' ? '<hr>' : `<${c}>${HEADING.test(c) ? 'x' : ''}</${c}>`}`).join('\n'));
add('start-list', [START, END], 'The first li is closed by a start tag, the second by an end tag', times(2, CLOSED), '<ul>\n\t<li>one\n\t<li>two\n</ul>');
add('start-nested', [START], 'A closing start tag inside a nested element or block does not close the element', [SSR], `${S}<li><b><li>x</li></b></li>\n<p>{#if s}<div></div>{/if}</p>`);
add('start-none', [START], 'Start tags that close nothing', [], '<ul><li>x</li><li>y</li></ul>\n<dl><dt>a</dt><dd>b</dd></dl>\n<p>a<b>c</b></p>\n<div><p>x</p><div></div></div>');

// ---- html.autoclose.warning-end ------------------------------------------------------------------
add('end-one', [END], 'An element closed by the end tag of its parent', [CLOSED], '<div><span>x</div>');
add('end-many', [END], 'Three elements closed by one end tag', times(3, CLOSED), '<div><b><i><u>x</div>');
add('end-shadow-slot', [END], 'A slot element in a shadow root is a regular element', [CLOSED], '<div shadowrootmode="open"><slot>x</div>');
add('end-named', [END], 'The end tag names the element most recently closed by a start tag: only the start tag gives a warning', [CLOSED], `${S}<p>{#if s}<p>a<div></div>{/if}<span>b</p>`.replace('{#if s}', '{#snippet g()}').replace('{/if}', '{/snippet}'));
add('end-named-reset', [END], 'An end tag that leaves the parent of that element closed before', times(2, CLOSED), '<p>{#snippet g()}<p>a<div></div>{/snippet}<b></b><span>b</p>');
add('end-named-inside', [END], 'An end tag inside the block, which does not close the parent of that element', [CLOSED], '<p>{#snippet g()}<p>a<div><b></b></div><i></i>{/snippet}<span>b</p>');
add('end-named-whole', [END], 'A textarea, a style, a script, a void and a self-closing element have no end tag that resets it', [CLOSED], '<p>{#snippet g()}<p>a<div></div>{/snippet}<textarea></textarea><style></style><br><b /><span>b</p>'.replace('<b />', '<img alt="" />'));
add('end-named-component', [END], 'The end tag of a component resets it', times(2, CLOSED), `${CHILD}<p>{#snippet g()}<p>a<div></div>{/snippet}<Child></Child><span>b</p>`);
add('end-ignored', [START, END], 'A svelte-ignore comment before the element, or before a script, suppresses no warning of the parser', times(2, CLOSED), '<!-- svelte-ignore element_implicitly_closed -->\n<script>\n\tlet { a } = $props();\n</script>\n\n<!-- svelte-ignore element_implicitly_closed -->\n<ul><li>{a}<li>b</ul>');
add('end-explicit', [END], 'Elements closed by their own end tags', [], '<div><b><i>x</i></b></div>');

// ---- html.autoclose.end-tag-error, for elements that are no regular elements ----------------------
add('error-slot', [END_ERROR], 'An end tag does not close a legacy slot element implicitly', INVALID, '<div><slot>x</div>');
add('error-slot-inside', [END_ERROR], 'The process closes a regular element and then reaches a legacy slot element', INVALID, '<div><slot><b>x</div>');
add('error-slot-block', [END_ERROR], 'A legacy slot element and its parent in a block', INVALID, '{#if true}<ul><li><slot name="a">x</li></ul>{/if}');
add('error-slot-autoclosed', [END_AUTOCLOSED], 'The same when the end tag names the element most recently closed by a start tag', AUTOCLOSED, '<li><slot><b><li>a<li>b</li></li>');
add('error-title', [END_ERROR], 'A title element whose parent is svelte:head', INVALID, '<svelte:head><title>x</svelte:head>');
add('error-none', [END_ERROR], 'A title element with another parent than svelte:head is a regular element, and a slot element with its own end tag is no error', [CLOSED], '<svelte:head><noscript><title>x</noscript></svelte:head>\n<svg><title>x</title></svg>\n<div><slot><b>x</b></slot></div>');

// ---- the table that is only compared with the reference ------------------------------------------
/** @type {string[]} */
const TABLE = [];
const PARENTS = 'li dt dd p rt rp optgroup option thead tbody tfoot tr td th form a button h1 h6 colgroup table head html frameset template div dl x-a slot title'.split(' ');
const CHILDREN = 'li dt dd p div rt rp optgroup option tr td th tbody thead tfoot style template form a button h2 col caption colgroup body head html frame frameset meta x-a slot title b'.split(' ');
const VOID = new Set(['col', 'frame', 'meta', 'br', 'hr']);
const wrap = (/** @type {string} */ n, /** @type {string} */ x) => (VOID.has(n) ? `<${n}>` : `<${n}>${x}</${n}>`);
/** The constructs between a parent and a child. @type {Array<(x: string) => string>} */
const BETWEEN = [
	(x) => x,
	(x) => wrap('b', x),
	(x) => wrap('x-b', x),
	(x) => wrap('dl', x),
	(x) => wrap('template', x),
	(x) => `{#if 1}${x}{/if}`,
	(x) => `{#each [1] as v}<b>${x}</b>{/each}`,
	(x) => `<b>{#key 1}${x}{/key}</b>`,
	(x) => `{#await 1 then v}<x-b><i>${x}</i></x-b>{/await}`,
	(x) => `<svelte:boundary>${x}</svelte:boundary>`,
	(x) => `<b><Child>${x}</Child></b>`,
	(x) => `<svelte:element this={'b'}><i>${x}</i></svelte:element>`,
	(x) => `{#snippet g()}<b>${x}</b>{/snippet}`,
	(x) => `<Child><svelte:fragment slot="x"><b>${x}</b></svelte:fragment></Child>`,
	(x) => `<slot name="q">${x}</slot>`,
	(x) => `<div shadowrootmode="open"><slot>${x}</slot></div>`
];
for (const p of PARENTS) for (const c of CHILDREN) for (const f of BETWEEN) TABLE.push(wrap(p, f(wrap(c, ''))));
for (const p of [...PARENTS, 'body', 'select', 'caption']) for (const f of BETWEEN) for (const t of ['x', "{'x'}", ' \t\n', '&#13;', '&nbsp;', '\u2028', '\v', '<!--x-->', '{@html 1}']) TABLE.push(wrap(p, f(t)));
// sequences of tags: every sequence of the pieces that both parsers accept
const PIECES = ['<p>', '<li>', '<div>', '<b>', '</p>', '</li>', '</div>', '</b>', '{#if 1}', '{/if}', '<textarea></textarea>', '<br>'];
/** Whether the blocks are balanced and the end tags name something that was open. @param {string[]} s */
const plausible = (s) => {
	let blocks = 0;
	for (const [k, t] of s.entries()) {
		if (t === '{#if 1}') blocks++;
		if (t === '{/if}' && blocks-- === 0) return false;
		if (t[1] === '/' && !s.slice(0, k).includes(`<${t.slice(2)}`)) return false;
	}
	return blocks === 0 && !/^<(textarea|br)/.test(s[0]);
};
/** @type {string[][]} */
let level = [[]];
for (let n = 1; n <= 5; n++) {
	level = level.flatMap((s) => PIECES.map((t) => [...s, t]));
	for (const s of level) if (plausible(s)) TABLE.push(s.join(''));
}
// longer ones, from a linear congruential generator with a fixed seed
let seed = 20;
const next = (/** @type {number} */ n) => (seed = (seed * 1103515245 + 12345) % 2147483648) % 65536 % n;
for (let k = 0; k < 60000; k++) {
	const s = Array.from({ length: 6 + next(6) }, () => PIECES[next(PIECES.length)]);
	if (plausible(s)) TABLE.push(s.join(''));
}

// elements that are no regular elements, in every sequence of up to six tags
for (const [a, z, odd] of [['', '', 'slot'], ['<svelte:head>', '</svelte:head>', 'title'], ['<div shadowrootmode="open">', '</div>', 'slot']]) {
	const pieces = [`<${odd}>`, `</${odd}>`, '<p>', '</p>', '<div>', '</div>'];
	/** @type {string[][]} */
	let seqs = [[]];
	for (let n = 1; n <= 6; n++) {
		seqs = seqs.flatMap((s) => pieces.map((t) => [...s, t]));
		for (const s of seqs) if (s.includes(pieces[0]) && plausible(s)) TABLE.push(a + s.join('') + z);
	}
}

// ---- the model and the reference -----------------------------------------------------------------
/** @typedef {{ code: string, start: number, stop: number }} Found */
/** A diagnostic with its place. @param {Found} d */
const placed = (d) => (d.code === CLOSED ? `${d.code}@${d.start}` : `${d.code}@${d.start}-${d.stop}`);
/** @param {any} w @returns {Found} */
const found = (w) => ({ code: w.code, start: w.position?.[0], stop: w.position?.[1] });
/** The reference. @param {string} source */
function reference(source) {
	try {
		return { warnings: compile(source, { filename: FILENAME }).warnings.map(found) };
	} catch (e) {
		return { error: found(e) };
	}
}

/** The diagnostics of `check-structure` for each source text; null when the front end rejects it. @param {string[]} list @returns {Promise<Array<Found[] | null>>} */
async function model(list) {
	const convs = list.map((s) => {
		try {
			return convert(s, {});
		} catch {
			return null;
		}
	});
	const items = list.map((s, k) => {
		const item = astItem(s, { fragments: convs[k]?.syntax.fragments ?? [] });
		return { ...item, declarations: declarations(s, item) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	/** @type {any[]} */
	const inputs = [];
	const at = asts.map((/** @type {any} */ a, /** @type {number} */ k) => {
		// the reference rejects the source text: no JavaScript facts, which `closing` does not need
		const conv = convs[k] ?? { syntax: { externals: [], fragments: [] }, static: { bound: [], sites: [] }, options: { runes: null, customElement: false, experimentalAsync: false } };
		if (!a.ok) return -1;
		const rk = rekey(a.component, conv.syntax, conv.static);
		return inputs.push(codesInput({ ...conv, component: a.component, syntax: rk.syntax, static: rk.static }, list[k], {}, { filename: FILENAME, warnings: [] })) - 1;
	});
	const outs = inputs.length ? run('check-structure', inputs) : [];
	return at.map((/** @type {number} */ i, /** @type {number} */ k) => {
		if (i < 0) return null;
		const o = outs[i];
		if (o.error) throw new Error(`${JSON.stringify(list[k])}: ${o.error}`);
		if (o.closing.error) return [{ code: o.closing.error, start: -1, stop: -1 }];
		if (!convs[k]) return null;
		const spans = (/** @type {any[]} */ l) => JSON.stringify(l.map((s) => [s.start, s.stop]));
		const closed = o.diagnostics.filter((/** @type {any} */ d) => d.code === CLOSED).map((/** @type {any} */ d) => d.span);
		if (spans(closed) !== spans(o.closing.warnings)) throw new Error(`${JSON.stringify(list[k])}: checkAll and closing differ: ${JSON.stringify(o)}`);
		return o.diagnostics.map((/** @type {any} */ d) => ({ code: d.code, start: d.span.start, stop: d.span.stop }));
	});
}

const CODES = [ERROR, SSR, CLOSED];
const sources = [...CASES.map((c) => c.source), ...new Set(TABLE)];
// the reference first: it throws the first error, so a source text with an error of another rule says nothing
const refs = sources.map(reference);
const kept = sources.map((_, k) => k).filter((k) => k < CASES.length || refs[k].warnings || [ERROR, ...CLOSING].includes(refs[k].error?.code ?? ''));
/** @type {Map<number, Found[] | null>} */
const outs = new Map();
for (let a = 0; a < kept.length; a += 5000) {
	const part = kept.slice(a, a + 5000);
	(await model(part.map((k) => sources[k]))).forEach((o, j) => outs.set(part[j], o));
}
let differences = 0;
for (const k of kept) {
	const ref = refs[k];
	const got = outs.get(k);
	if (CLOSING.includes(ref.error?.code ?? '') || got?.some((d) => CLOSING.includes(d.code))) {
		// null: the grammar rejects the source text (tools/lean-packages/02-markup-01.js)
		if (got ? got[0].code === ref.error?.code : k >= CASES.length) continue;
	}
	const errors = (got ?? []).filter((d) => d.code === ERROR).map(placed);
	const mine = !got ? 'rejected' : JSON.stringify(errors.length ? errors : got.map(placed).sort());
	const theirs = JSON.stringify(ref.error ? placed(ref.error) : (ref.warnings ?? []).filter((w) => CODES.includes(w.code)).map(placed).sort());
	if (got && ref.error ? errors.includes(placed(ref.error)) : mine === theirs) continue;
	if (++differences <= 20) console.error(`the model and the reference differ:\n${sources[k]}\nmodel:     ${mine}\nreference: ${theirs}\n`);
}
if (differences) {
	console.error(`${differences} of ${kept.length} components differ`);
	process.exit(1);
}

// ---- the tests -----------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
/** @type {string[]} */
const unexpected = [];
CASES.forEach((c, k) => {
	const codes = /** @type {Found[]} */ (outs.get(k)).map((d) => d.code);
	const error = codes.includes(ERROR) ? ERROR : codes.find((x) => CLOSING.includes(x));
	const result = error === ERROR ? 'error' : (error ?? [...codes].sort());
	if (JSON.stringify(result) !== JSON.stringify(Array.isArray(c.expect) ? [...c.expect].sort() : c.expect)) unexpected.push(`${c.name}: the model gives ${JSON.stringify(codes)}`);
	// the other rules must not add a warning
	const other = (refs[k].warnings ?? []).map((w) => w.code).filter((w) => !CODES.includes(w));
	if (other.length) unexpected.push(`${c.name}: other warnings: ${other}`);
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/02-markup-06.js from the Lean model of the static semantics
// (formal/lean/SvelteStatic/Pkg02Markup06*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.what} (generated from the Lean model)`)},
	kind: '${error ? 'compile-error' : codes.length ? 'compile-warning' : 'compile'}',
	${error ? `error: { code: '${error}' }` : `warnings: ${JSON.stringify(result)}`}
});
`
	);
});

if (unexpected.length) {
	console.error(unexpected.join('\n'));
	process.exit(1);
}

// ---- the files -----------------------------------------------------------------------------------
if (new Set(CASES.map((c) => c.name)).size !== CASES.length) throw new Error('two cases have the same name');
const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
if (check) {
	/** @type {string[]} */
	const problems = present.filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${CASES.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${CASES.length} tests written, ${kept.length} components compared with the reference`);
}
