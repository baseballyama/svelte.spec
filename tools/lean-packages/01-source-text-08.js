#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-01-source-text-08) for the detection of TypeScript and the byte
 * order mark (chapter 01, the work package 01-source-text-08) from the Lean model of the syntax
 * (formal/lean/SvelteSyntax/Pkg01SourceText08*.lean, Annex D.4).
 *
 * `svelte-model component-front` gives, for a source text, [TS] (`isTs`), the code of its syntax error, or its abstract
 * syntax (`front`). It gets the answers of the parsers for both values of [TS]. `ts` and `code` of a case are what the
 * requirements of the case prescribe; the script fails if the model gives anything else.
 *
 * Before the tests are written, the model is compared with the reference on the cases and on the source texts of `TABLE`:
 * the code of the syntax error, or the nodes of the parsed component with the data of its texts. [TS] is also compared with the
 * search with the regular expression of the reference, on these texts and on random ones.
 *
 *   node tools/lean-packages/01-source-text-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import * as acorn from 'acorn';
import { tsPlugin } from '@sveltejs/acorn-typescript';
import { parse } from 'svelte/compiler';
import { extractGrammar } from '../../grammar/extract.js';
import { externals, preprocess } from '../../grammar/externals.js';
import { compileGrammar } from '../../grammar/peg.js';
import { BIN, namedReferences } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-01-source-text-08';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

/** @typedef {{ name: string, spec: string[], what: string, source: string, ts: boolean, code?: string, text?: string }} Case */
/** @type {Case[]} */
const CASES = [];
const TS = (/** @type {string} */ id) => `source.ts.${id}`;
const LANG = TS('lang-attribute');
/** [TS] is true: the component runs, and the text of its elements is `text`.
 *  @param {string} name @param {string[]} spec @param {string} what @param {string} source @param {string} text */
const typed = (name, spec, what, source, text) => CASES.push({ name, spec, what, source, ts: true, text });
/** [TS] is false: the TypeScript syntax of the component is a syntax error.
 *  @param {string} name @param {string[]} spec @param {string} what @param {string} source */
const plain = (name, spec, what, source) => CASES.push({ name, spec, what, source, ts: false, code: 'js_parse_error' });
const A = 'let a: number = 1;';
const P = '<p>{a as number}</p>';

typed('lang-double', [LANG], 'lang="ts": the script and the template are TypeScript', `<script lang="ts">${A}</script>${P}`, '1');
typed('lang-single', [LANG], "lang='ts' after another attribute", `<script module lang='ts'>const a: number = 2;</script>${P}`, '2');
typed('lang-unquoted', [LANG], 'lang=ts before the > of the start tag', `<script lang=ts>${A}</script>${P}`, '1');
typed('lang-unquoted-space', [LANG], 'lang=ts before a space', `<script lang=ts module>const a: number = 2;</script>${P}`, '2');
typed('lang-line-feeds', [LANG], 'Line feeds around lang="ts"', `<script\n\tlang="ts"\n>${A}</script>${P}`, '1');
typed('lang-template', [LANG], 'The script has no TypeScript syntax, the template before it has', `<p>{(1 as number) + a!}</p><script lang="ts">let a = 2;</script>`, '3');
typed('lang-module-only', [LANG, TS('first-match')], 'The attribute of the module script counts for the instance script', `<script module lang="ts">const b = 1;</script><script>${A}</script>${P}`, '1');
typed('lang-second-script', [LANG, TS('first-match')], 'The first script has no lang: the attribute of the second one counts for both', `<script module>const b: number = 1;</script><p>{b}</p><script lang="ts">${A}</script>${P}`, '11');
typed('lang-generics', [LANG], 'A quoted value before lang contains >', `<script generics="T extends Map<string, number>" lang="ts">let { a = 1 }: { a?: T | number } = $props();</script><p>{a}</p>`, '1');
typed('lang-after-context', [LANG], 'The first script has a quoted attribute and no lang', `<script context="module">const b = 1;</script><script lang="ts">${A}</script>${P}`, '1');
plain('lang-later-value', [LANG, TS('raw-text')], 'A later lang= of the same start tag is the value that R captures', `<script lang="ts" data-lang="js">${A}</script>`);
plain('lang-hidden', [LANG], 'A > in a value and an attribute without a value before lang: R does not match', `<script generics="T extends Map<string, number>" module lang="ts">const a: number = 1;</script>`);
plain('lang-comment-in-string', [LANG, TS('comment')], '<!-- in a string literal and a later --> are a comment for R', `<script module>const c = '<!--';</script><script lang="ts">${A} let b = '-->';</script>`);

plain('first-js', [TS('first-match'), TS('other-values')], 'lang="js" in the first script, lang="ts" in the second', `<script module lang="js">const b = 1;</script><script lang="ts">${A}</script>`);
typed('first-ts', [TS('first-match')], 'lang="ts" in the first script, lang="js" in the second', `<script module lang="ts">const b = 1;</script><script lang="js">${A}</script>${P}`, '1');

plain('other-js', [TS('other-values')], 'lang="js"', `<script lang="js">${A}</script>`);
plain('other-typescript', [TS('other-values')], 'lang="typescript"', `<script lang="typescript">${A}</script>`);
plain('other-prefix', [TS('other-values')], 'lang=tsx, without quotation marks', `<script lang=tsx>${A}</script>`);
plain('other-empty', [TS('other-values')], 'lang=""', `<script lang="">${A}</script>`);
plain('other-space', [TS('other-values')], 'lang="ts "', `<script lang="ts ">${A}</script>`);
plain('other-template', [TS('other-values')], 'lang="js": the template is not TypeScript', `<script lang="js">let a = 1;</script>${P}`);
typed('other-empty-first', [TS('other-values')], 'R does not match lang="", and the next script decides', `<script module lang="">const b: number = 1;</script><script lang="ts">${A}</script>${P}`, '1');
typed('other-space-first', [TS('other-values')], 'R does not match lang="a b", and the next script decides', `<script module lang="a b">const b: number = 1;</script><script lang="ts">${A}</script>${P}`, '1');

typed('raw-string', [TS('raw-text')], 'A start tag in a string literal of the script', `<script>const s = '<script lang="ts">'; ${A}</script>${P}`, '1');
typed('raw-expression', [TS('raw-text')], 'A start tag in an expression tag', `<p>{'<script lang="ts">'.length as number}</p>`, '18');
typed('raw-attribute', [TS('raw-text')], 'A start tag in the value of an attribute', `<p title='<script lang="ts">'>{1 as number}</p>`, '1');
typed('raw-nested', [TS('raw-text')], 'A script element that is not at the top level', `{#if false}<script lang="ts"></script>{/if}<p>{1 as number}</p>`, '1');
typed('raw-data-lang', [TS('raw-text')], 'The attribute data-lang="ts"', `<script data-lang="ts">${A}</script>${P}`, '1');
plain('raw-string-js', [TS('raw-text'), TS('first-match')], 'A start tag with lang="js" in a string literal, before lang="ts"', `<script module>const s = '<script lang="js">';</script><script lang="ts">${A}</script>`);

plain('comment-ts', [TS('comment')], 'lang="ts" only in an HTML comment', `<!-- <script lang="ts"> --><script>${A}</script>`);
typed('comment-js', [TS('comment')], 'lang="js" in an HTML comment of two lines before lang="ts"', `<!-- >\n<script lang="js"> --><script lang="ts">${A}</script>${P}`, '1');
typed('comment-ends', [TS('comment')], 'The comment ends at the first -->', `<!-- a --><script lang="ts">${A}</script>${P}<!-- b -->`, '1');

plain('space-after', [TS('no-space-after-equals')], 'White space after the = of lang= "ts"', `<script lang= "ts">${A}</script>`);
plain('line-feed-after', [TS('no-space-after-equals')], 'A line feed after the = of lang, and no quotation marks', `<script lang=\nts>${A}</script>`);
plain('space-after-context', [TS('no-space-after-equals')], 'White space after the = of lang, after a quoted attribute', `<script context="module" lang= "ts">const a: number = 1;</script>`);
typed('space-first', [TS('no-space-after-equals')], 'White space after the = of lang in the first script: the next script decides', `<script module lang= "ts">const b: number = 1;</script><script lang="ts">${A}</script>${P}`, '1');

plain('case-script', [TS('case-sensitive')], '<SCRIPT lang="ts"> does not count', `{#if false}<SCRIPT lang="ts"></SCRIPT>{/if}<script>${A}</script>`);
plain('case-lang', [TS('case-sensitive')], 'LANG="ts" does not count', `<script LANG="ts">${A}</script>`);
plain('case-value', [TS('case-sensitive'), TS('other-values')], 'lang="TS" is another value', `<script lang="TS">${A}</script>`);

const B = '\uFEFF';
/** @param {string} name @param {string[]} spec @param {string} what @param {string} source */
const bom = (name, spec, what, source) => CASES.push({ name, spec, what, source, ts: false });
bom('bom-leading', ['source.bom.leading'], 'U+FEFF before the first element is ignored', `${B}<p>a</p>b`);
typed('bom-script', ['source.bom.leading'], 'U+FEFF before the script', `${B}<script lang="ts">${A}</script>${P}`, '1');
bom('bom-twice', ['source.bom.leading', 'source.bom.not-elsewhere'], 'Only the first of two U+FEFF is ignored', `${B}${B}<p>a</p>`);
bom('bom-between', ['source.bom.not-elsewhere'], 'U+FEFF between elements and in the text of an element', `<p>a</p>${B}<b>${B}c&amp;${B}&lt;</b>`);
bom('bom-children', ['source.bom.not-elsewhere'], 'U+FEFF after the start tag, between the children and before the end tag', `<p>${B}<b>a</b>${B}<i>b</i>${B}</p>`);
bom('bom-block', ['source.bom.not-elsewhere'], 'U+FEFF at the start and at the end of the content of a block', `<p>{#if true}${B}<b>a</b>${B}{/if}</p>`);
bom('bom-before-end', ['source.bom.not-elsewhere'], 'U+FEFF before other text at the end', `<p>a</p>${B}.`);

// ---- the table for the comparison with the reference -----------------------------------------------
/** @type {string[]} */
const TABLE = [];
const PROBE = '<p>{1 as a}</p>';
const TAGS = [
	' lang="ts"', " lang='ts'", ' lang=ts', ' lang=ts ', ' lang=ts\n', ' lang="ts"\n', '\tlang="ts"', 'lang="ts"', ' lang="ts" module', ' lang=ts module', ' module lang=ts',
	' lang="js"', ' lang=js', ' lang=""', ' lang="ts ', ' lang="ts "', ' lang=" ts"', ' lang="a b"', ' lang="tss"', ' lang=tss', ' lang="TS"', ' LANG="ts"', ' Lang="ts"', ' lang', ' lang=',
	' lang= "ts"', ' lang ="ts"', ' lang = "ts"', ' lang=\n"ts"', ' lang=\tts', ' lang=\t"ts"', ' lang= ts', ' lang="ts\'', ' lang="ts"a', ' lang="ts"/', ' lang=ts/',
	' data-lang="ts"', ' data-lang="js" lang="ts"', ' lang="ts" data-lang="js"', ' lang="js" data-lang="ts"', ' lang="ts" title="lang=js"', ' lang="ts" title="lang= js"', ' lang="ts" a="lang="',
	' generics="A<B>" lang="ts"', " generics='A<B>' lang='ts'", ' module generics="A<B>" lang="ts"', ' generics="A<B>" module lang="ts"', ' generics="A<B>" lang=ts module', ' generics="A<B>"lang="ts"',
	' context="module" lang="ts"', ' context="module"', ' context="module" lang= "ts"', ' generics="A<B>" lang="ts" context="module"', ' a="x" b=\'y="z\' lang="ts"', ' a="lang=" lang="ts"',
	' generics="A<B>" lang="js" lang="ts"', ' a=b> lang="ts"', ' a="b>c" d=\'e>f\' lang="ts"', ' a="b>c" d=e>f lang="ts"', ' generics="A<B>" lang= "ts"', ''
];
const AFTER = ['', '<script lang="ts"></script>', '<script lang="js"></script>'];
for (const t of TAGS) {
	for (const r of AFTER) TABLE.push(`<script module${t}></script>${r}${PROBE}`, `<script${t}>a</script >${r.replace('><', ' module><')}${PROBE}`);
	TABLE.push(`<script>'<script${t}>'</script>${PROBE}`, `<!-- <script${t}> -->${PROBE}`, `<!-- <script${t}> --><script lang="ts"></script>${PROBE}`, `<p><script${t}></script></p>${PROBE}`);
	TABLE.push(`<SCRIPT${t}></SCRIPT>${PROBE}`, `<scripts${t}></scripts>${PROBE}`, `<style${t}></style>${PROBE}`, `{'<script${t.replaceAll("'", '"').replaceAll('\n', '\t')}>'}${PROBE}`, `<script${t}`, `<!-- <script${t}>`);
}
for (const c of ['<!---->', '<!--->', '<!-- > -->', '<!-- -- > -->', '<!-- --><!-- ', "{'<!--'}", "{'<!--'}{'-->'}", '<', '<!- ', '<scr', "{'<script '}", "{'<script a=\"'}", '{1<a}'])
	for (const s of ['<script lang="ts"></script>', '<script lang="js"></script>', '<!-- --><script lang="ts"></script>']) TABLE.push(`${c}${s}${PROBE}`, `<p>${c}</p>${s}${PROBE}`);
const PARTS = ['', B, `${B}${B}`, ' ', `\n${B}`, `${B} `, `${B}\n${B}`, `a${B}`, `&amp${B}`, `&#38${B}`, `&${B}amp;`, `&lt;${B}&gt;`];
const HOLES = ['0<p>1</p>2', '0{#if a}1{/if}2', '0{#if a}1{:else}2{/if}', '0{#each a as b}1{:else}2{/each}', '0{#key a}1{/key}2', '0<p>1<b>2</b>0{a}1</p>2', '0<!--1-->2', '0{1}1{2}2', '0<p a="1">2</p>', '0<script>1</script>2', '0<style>1</style>2', '0<textarea>1</textarea>2'];
for (const h of HOLES) for (const [i, x] of PARTS.entries()) for (const [j, y] of PARTS.entries()) TABLE.push(h.replaceAll(/[012]/g, (d) => [x, y, PARTS[(i + j) % PARTS.length]][+d]));

/** Texts for the search with R alone: start tags, comments and quotation marks in any order, the same on every run. @type {string[]} */
const RANDOM = [];
{
	const PIECES = ['<script', '<script ', '<script\n', ' ', '\n', '\t', '\u00a0', B, '>', '>', '/', 'lang=', 'lang=', ' lang=', 'lang', '=', 'ts', '"ts"', "'ts'", 'js', '"js"', '"', "'", '"', "'", 'a', ' a=b ', ' a="b>c" ', " a='b' ", '<!--', '-->', '--', '<', 's', '</script>', '<SCRIPT lang="ts">', '<script lang="ts">', '<script lang="js">'];
	let seed = 1;
	const next = (/** @type {number} */ n) => ((seed = (seed * 48271) % 2147483647), seed % n);
	for (let i = 0; i < 6000; i++) RANDOM.push(Array.from({ length: 2 + next(14) }, () => PIECES[next(PIECES.length)]).join(''));
}

// ---- the answers of the parsers --------------------------------------------------------------------
/** @type {Array<{ name: string, start: number, end: number }>} */
let recorded = [];
const recording = Object.fromEntries(
	Object.entries(externals).map(([name, ext]) => [
		name,
		{
			...ext,
			match: (/** @type {any} */ ctx, /** @type {number} */ index) => {
				const end = ext.match(ctx, index);
				recorded.push({ name, start: index, end });
				return end;
			}
		}
	])
);
const { productions, errors } = extractGrammar(path.join(ROOT, 'spec'));
if (errors.length) throw new Error(errors.map((e) => e.message).join('\n'));
const grammar = compileGrammar(productions, recording);

const TSParser = /** @type {any} */ (acorn.Parser.extend(tsPlugin()));
/** The text around one match of an external nonterminal, for the parser of TypeScript. @type {Record<string, [string, string]>} */
const AROUND = { Expression: ['(', '\n)'], EachBlockExpression: ['(', '\n)'], Pattern: ['(', '\n) => 0'], Program: ['', ''] };

/** The source ranges of the TypeScript nodes in one match with [TS] true (sec-grammar-notation-ts-retry).
 *  @param {string} text @param {{ name: string, start: number, end: number }} match */
function typescriptNodes(text, { name, start, end }) {
	const [before, after] = AROUND[name];
	/** @type {Array<[number, number]>} */
	const nodes = [];
	(function walk(/** @type {any} */ n) {
		if (Array.isArray(n)) return n.forEach(walk);
		if (!n || typeof n !== 'object') return;
		if (typeof n.type === 'string' && (n.type.startsWith('TS') || n.importKind === 'type' || n.exportKind === 'type')) nodes.push([n.start, n.end]);
		for (const [k, v] of Object.entries(n)) if (k !== 'loc') walk(v);
	})(TSParser.parse(' '.repeat(start - before.length) + before + text.slice(start, end) + after, { sourceType: 'module', ecmaVersion: 16, locations: true }));
	return nodes;
}

/** The input of `component-front` for a source text: the answers for both values of [TS]. @param {string} source */
function frontItem(source) {
	if (/[\ud800-\udfff]/.test(source)) throw new Error('the source texts of this script are in the Basic Multilingual Plane');
	const { text, lfOnly } = preprocess(source);
	/** @type {Map<string, { name: string, start: number, end: number }>[]} */
	const both = [false, true].map((ts) => {
		recorded = [];
		grammar.parse(text, 'Component', { ts, lfOnly });
		return new Map(recorded.map((r) => [`${r.name}:${r.start}`, r]));
	});
	const keys = new Map([...both[0], ...both[1]]);
	for (let i = 0; i < text.length; i++)
		if (text.charCodeAt(i) >= 128) for (const name of ['UnicodeIDStart', 'UnicodeIDContinue']) keys.set(`${name}:${i}`, { name, start: i, end: -1 });
	/** @param {boolean} ts */
	const table = (ts) =>
		[...keys].map(([key, { name, start }]) => {
			const end = both[+ts].get(key)?.end ?? externals[name].match(/** @type {any} */ ({ source: text, ts, lfOnly, error: null }), start);
			return { external: name[0].toLowerCase() + name.slice(1), start, stop: end >= 0 ? end : null };
		});
	return {
		source,
		externals: table(false),
		externalsTs: table(true),
		typed: [...both[1].values()]
			.filter((r) => r.end >= 0 && AROUND[r.name])
			.map((r) => ({ ext: r.name[0].toLowerCase() + r.name.slice(1), start: r.start, end: r.end, nodes: typescriptNodes(text, r) })),
		declarations: [],
		declarationsTs: []
	};
}

// ---- the model -----------------------------------------------------------------------------------
const all = [...new Set([...CASES.map((c) => c.source), ...TABLE])];
const refs = await namedReferences();
/** @type {any[]} */
const outs = JSON.parse(
	execFileSync(BIN, ['component-front'], {
		input: JSON.stringify({
			namedReferences: refs.one,
			namedReferencesTwo: refs.two,
			// [TS] does not depend on the answers of the parsers
			items: [...all.map(frontItem), ...RANDOM.map((source) => ({ source, externals: [], externalsTs: [], typed: [], declarations: [], declarationsTs: [] }))]
		}),
		encoding: 'utf8',
		maxBuffer: 1 << 28
	})
);

/** The regular expression R of the reference, which is also that of the clause. */
const R = /const regex_lang_attribute =\s*\/(.*)\/g;/.exec(fs.readFileSync(path.join(ROOT, 'node_modules/svelte/src/compiler/phases/1-parse/index.js'), 'utf8'))?.[1];
if (!R || !fs.readFileSync(path.join(ROOT, 'spec/01-source-text/01-source-text-processing.md'), 'utf8').includes(`\n/${R}/g\n`)) throw new Error('R of the clause is not that of the reference');
/** [TS] as the constructor of the parser of the reference computes it. @param {string} source */
function referenceTs(source) {
	const re = new RegExp(/** @type {string} */ (R), 'g');
	const text = source.replace(/^\ufeff/, '');
	let m;
	do m = re.exec(text);
	while (m && m[0][1] !== 's');
	return m?.[2] === 'ts';
}
const count = { true: 0, false: 0 };
[...all, ...RANDOM].forEach((s, k) => {
	const ts = referenceTs(s);
	count[`${ts}`]++;
	if (outs[k].ts !== ts) throw new Error(`the model gives [TS] ${outs[k].ts} and R of the reference ${ts} for ${JSON.stringify(s)}`);
});

/** The fragments directly in a node of the reference. @param {any} n @returns {any[]} */
const fragments = (n) =>
	n.type === 'RegularElement' || n.type === 'KeyBlock' ? [n.fragment] : n.type === 'IfBlock' ? [n.consequent, n.alternate] : n.type === 'EachBlock' ? [n.body, n.fallback] : [];
/** A node of the reference: its span, and its data for a text or the nodes in it. @param {any} n @returns {any} */
const sameNode = (n) => [n.start, n.end, n.type === 'Text' ? n.data : fragments(n).filter(Boolean).map((f) => f.nodes.map(sameNode))];
/** @param {any} n @returns {any} */
const modelNode = (n) => {
	if (n.text) return [n.text.t.span.start, n.text.t.span.stop, n.text.t.data];
	if (n.element) return [n.element.e.span.start, n.element.e.span.stop, [n.element.e.children.map(modelNode)]];
	if (n.ifBlock) return [n.ifBlock.b.span.start, n.ifBlock.b.span.stop, [...n.ifBlock.b.branches.map((/** @type {any} */ b) => b.body), n.ifBlock.b.alternate].filter(Boolean).map((l) => l.map(modelNode))];
	if (n.eachBlock) return [n.eachBlock.b.span.start, n.eachBlock.b.span.stop, [n.eachBlock.b.body, n.eachBlock.b.fallback].filter(Boolean).map((l) => l.map(modelNode))];
	if (n.keyBlock) return [n.keyBlock.b.span.start, n.keyBlock.b.span.stop, [n.keyBlock.b.body.map(modelNode)]];
	const o = /** @type {any} */ (Object.values(n)[0]);
	const span = o.span ?? /** @type {any} */ (Object.values(o).find((v) => /** @type {any} */ (v)?.span))?.span;
	return [span.start, span.stop, []];
};
/** What the reference makes of a source text. @param {string} source */
function reference(source) {
	try {
		const ast = /** @type {any} */ (parse(source, { modern: true }));
		const scripts = [ast.module, ast.instance].filter(Boolean).sort((a, b) => a.start - b.start);
		return JSON.stringify([scripts.map((s) => [s.start, s.end]), ast.css ? [[ast.css.start, ast.css.end]] : [], ast.fragment.nodes.map(sameNode)]);
	} catch (e) {
		return /** @type {any} */ (e).code ?? /** @type {any} */ (e).message;
	}
}
/** The same of the model. @param {any} o */
const modelled = (o) =>
	o.code ??
	JSON.stringify([
		o.component.scripts.map((/** @type {any} */ s) => [s.span.start, s.span.stop]),
		o.component.styles.map((/** @type {any} */ s) => [s.start ?? s.span.start, s.stop ?? s.span.stop]),
		o.component.fragment.map(modelNode)
	]);
/** Early errors, which the reference reports while it parses: no syntax errors, and so not in the model. */
const EARLY = ['attribute_duplicate', 'script_duplicate', 'tag_invalid_name'];
/** The code of a static attribute whose value begins with a quotation mark that is not closed, or that is cut after its `=`, is not the
 *  subject of this package: the classifier of `front` gives `unexpected_eof` (`sourceCode` of Pkg01SourceText07 gives the code of the
 *  reference). In both, the source text is rejected. @param {string} s @param {string} m */
const quote = (s, m) => m === 'unexpected_eof' && (/^<(script|style)( module)? lang="ts( >|'>)/.test(s) || s === '<script lang=');
let differences = 0;
let early = 0;
let quotes = 0;
all.forEach((s, k) => {
	const [m, r] = [modelled(outs[k]), reference(s)];
	if (m === r) return;
	if (EARLY.includes(r)) return void early++;
	if (quote(s, m) && !r.startsWith('[')) return void quotes++;
	differences++;
	if (differences <= 60) console.error(`the model and the reference differ for ${JSON.stringify(s)}\n  model:     ${m}\n  reference: ${r}`);
});
if (differences) {
	console.error(`${differences} of ${all.length} source texts differ`);
	process.exit(1);
}

// ---- the tests -----------------------------------------------------------------------------------
/** The texts and the elements in document order. @param {any[]} nodes @returns {any[]} */
const shape = (nodes) => nodes.flatMap((n) => (n.ifBlock ? shape(n.ifBlock.b.branches[0].body) : [n.text ? n.text.t.data : [n.element.e.name, ...shape(n.element.e.children)]]));

/** @type {Map<string, string>} */
const files = new Map();
for (const c of CASES) {
	const o = outs[all.indexOf(c.source)];
	if (files.has(`${c.name}/test.js`)) throw new Error(`two cases ${c.name}`);
	if (o.ts !== c.ts || o.code !== (c.code ?? null)) throw new Error(`${c.name}: the model gives [TS] ${o.ts} and ${o.code}, the requirements ${c.ts} and ${c.code}`);
	const lines = [`	spec: ${JSON.stringify(c.spec)},`, `	description: ${JSON.stringify(`${c.what} (generated from the Lean model)`)},`, `	kind: '${c.code ? 'compile-error' : 'runtime'}',`];
	if (c.code) lines.push(`	error: { code: ${JSON.stringify(c.code)} }`);
	else if (c.text) lines.push(`	test({ target, assert }) {`, `		assert.equal(Array.from(target.querySelectorAll('p'), (p) => p.textContent).join(''), ${JSON.stringify(c.text)});`, `	}`);
	else {
		// \ufeff is written as an escape, so that it is visible
		const s = JSON.stringify(shape(o.component.fragment)).replaceAll(B, '\\ufeff');
		lines.push(
			`	test({ target, assert }) {`,
			`		// the texts and the elements, without the empty texts and the comments that a renderer can add`,
			`		const shape = (nodes) => Array.from(nodes).filter((n) => n.nodeType === 1 || (n.nodeType === 3 && n.data !== '')).map((n) => (n.nodeType === 3 ? n.data : [n.localName, ...shape(n.childNodes)]));`,
			`		assert.deepEqual(shape(target.childNodes), ${s});`,
			`	}`
		);
	}
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/01-source-text-08.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax/Pkg01SourceText08*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
${lines.join('\n')}
});
`
	);
}

// ---- the files -----------------------------------------------------------------------------------
const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => !e.isDirectory()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
let changed = 0;
for (const [f, content] of files) {
	const p = path.join(OUT, f);
	if (fs.existsSync(p) && fs.readFileSync(p, 'utf8') === content) continue;
	changed++;
	if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
	else {
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, content);
	}
}
for (const f of present) {
	if (files.has(f)) continue;
	changed++;
	const p = path.join(OUT, f);
	if (check) console.error(`extra: ${path.relative(ROOT, p)}`);
	else {
		fs.rmSync(p);
		if (fs.readdirSync(path.dirname(p)).length === 0) fs.rmdirSync(path.dirname(p));
	}
}
console.log(`${KEY}: ${CASES.length} tests, ${changed} files ${check ? 'out of date' : 'written'}; ${all.length - early - quotes} source texts compared with the reference, left out: ${early} with an early error, ${quotes} with an unclosed value; [TS] compared with R on ${count.true + count.false} texts, ${count.true} with [TS] true`);
if (check && changed) process.exit(1);
