#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-10-template-tags-03 from the Lean model
 * of formal/lean/SvelteStatic/Pkg10TemplateTags03*.lean and
 * formal/lean/SvelteElements/Pkg10TemplateTags03*.lean (Annex D): the early errors of render tags, debug
 * tags, const tags and snippet blocks, HTML tags in custom renderer components, and the white space
 * after `{`.
 *
 *   node tools/lean-packages/10-template-tags-03.js [--check] [--model <svelte-model>]
 *
 * Every rejected form has a test of its own (`*-error-*`); the forms of a requirement that are accepted
 * are together in one component where the scoping permits it (`*-valid*`). The outcome of each test is
 * the output of `check-template-tags`. The script fails if the model reports several codes for one
 * source (the specification does not order early errors), if the outcome is not the one that the name of
 * the case states, if a hypothesis of the white space theorems (`Alone`, `Opened`) does not hold, or if
 * the renderer module of an input with an HTML tag is not the one of an input with the hypothesis `Input`.
 *
 * The component of each input is the abstract syntax that the model constructs from its own parse of the
 * source text (`ast-int`); the answers of the oracles come from tools/lean-check.
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '10-template-tags-03';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
if (args.includes('--model')) process.env.SVELTE_MODEL_BIN = args[args.indexOf('--model') + 1];

// after SVELTE_MODEL_BIN is set: front.js reads it when it is loaded
const { convert } = await import('../lean-check/convert.js');
const { astItem, runAst, BIN } = await import('../lean-syntax/front.js');
const { codesInput, warningCodes } = await import('../lean-check/codes.js');
const { extInput } = await import('../lean-check/es.js');
const { a11yCodes, a11yExtras } = await import('../lean-check/a11y.js');
const { sideTable, declarations } = await import('../lean-check/unified.js');

const WARNINGS = warningCodes(ROOT);
const A11Y = a11yCodes(path.join(ROOT, 'formal/lean'));
const FILENAME = '/main.svelte';

/* ------------------------------------------------------------------ the cases */

/** @type {{ name: string, spec: string[], description: string, source: string, co: any, want: string | null }[]} */
const cases = [];
const RUNES = { runes: true };
const LEGACY = { runes: false };
/** @param {string} body @param {{ ts?: boolean }} [opts] */
const component = (body, { ts = false } = {}) =>
	`<script${ts ? ' lang="ts"' : ''}>\n\timport C from './C.svelte';\n\tlet o = { s: 1 }, call = 's', y = 1, z = 2;\n</script>\n\n${body}\n`;
/** @param {string} name @param {string[]} spec @param {string} description @param {string} body @param {any} co @param {string | null} want @param {any} [opts] */
function add(name, spec, description, body, co, want, opts) {
	cases.push({ name, spec, description, source: component(body, opts), co, want });
}
/** One test for each of `forms`. @param {string} group @param {string[]} spec @param {string} code @param {(e: string) => string} wrap @param {any} co @param {string[]} forms @param {any} [opts] */
function errors(group, spec, code, wrap, co, forms, opts) {
	forms.forEach((e, i) => {
		const body = wrap(e);
		const text = body.replace(/^.*\{\/snippet\}\n/s, '').replace(/\n/g, '\\n').replace(/\t/g, '\\t').replace(/\u00a0/g, 'U+00A0');
		add(`${group}-error-${String(i + 1).padStart(2, '0')}`, spec, `${code}: ${text}`, body, co, code, opts);
	});
}

const SNIPPET = '{#snippet s(x)}x{/snippet}';
const render = (/** @type {string} */ e) => `${SNIPPET}\n{@render ${e}}`;

// ---- render tags
errors('render-expression', ['render.invalid-expression'], 'render_tag_invalid_expression', render, RUNES, [
	'o', '(o.s)', 'new o()', 'o`x`', 'o()?.x', '(o(), s())', 'o && s()', '() => s()'
]);
errors('render-expression-legacy', ['render.invalid-expression'], 'render_tag_invalid_expression', render, LEGACY, ['o']);
errors('render-method', ['render.call-apply-bind'], 'render_tag_invalid_call_expression', render, RUNES, [
	's.call(1)', 's?.apply(null)', 's.bind(null)', 'o[call]()', 'o[(call)]()', '(s.call)()', 'o.x?.y.bind()'
]);
errors('render-method-legacy', ['render.call-apply-bind'], 'render_tag_invalid_call_expression', render, LEGACY, ['s.call(1)']);
errors('render-method-ts', ['render.call-apply-bind', 'sec-typescript-erasure'], 'render_tag_invalid_call_expression', render, RUNES, [
	'(s.call as any)()', 's.call!()', 'o[call as any]()'
], { ts: true });
errors('render-spread', ['render.spread-argument'], 'render_tag_invalid_spread_argument', render, RUNES, [
	's(...o)', 's(1, ...o)', 's?.(...o, 1)', '(s(...o))'
]);
errors('render-spread-legacy', ['render.spread-argument'], 'render_tag_invalid_spread_argument', render, LEGACY, ['s(...o)']);
add('render-valid', ['render.invalid-expression', 'render.call-apply-bind', 'render.spread-argument'],
	'render tags with a call or an optional call, in parentheses or not; methods named by a literal, the result of bind, an optional chain in parentheses as the callee; arrays with a spread element as an argument',
	SNIPPET + ['s(1)', '((s(1)))', 's?.(1)', '(o?.s)()', 'o?.s(1)', 'o["call"]()', 'o[`call`]()', 's.bind(null)()', '(s?.call)()', '(s?.bind(null))()', 's(1)(2)', 'o.call.s()', 'call.s()', '(s.call, s)()', 'o.caller()', 's([...o])', 's((...a) => a)', 'o(...o)()'].map((e) => `\n{@render ${e}}`).join(''),
	RUNES, null);

// ---- debug tags
errors('debug', ['debug.invalid-arguments'], 'debug_tag_invalid_arguments', (e) => `{@debug ${e}}`, RUNES, [
	'o.s', 'o, o.s', '1', '-y', 'o()', '((o)), (o.s)', '(o, y), z', 'y = 1', 'this'
]);
errors('debug-legacy', ['debug.invalid-arguments'], 'debug_tag_invalid_arguments', (e) => `{@debug ${e}}`, LEGACY, ['o.s']);
add('debug-valid', ['debug.invalid-arguments'], 'debug tags with identifiers, in parentheses or not, and without arguments',
	['', ' o', ' (o)', ' o, y', ' (o, y)', ' (o), ((y)), z', ' ((o, y))', ' undefined'].map((e) => `{@debug${e}}`).join('\n'), RUNES, null);

// ---- const tags: sequence expressions
const inIf = (/** @type {string} */ e) => `{#if o}${e}{/if}`;
errors('const-sequence', ['const.sequence'], 'const_tag_invalid_expression', (e) => inIf(`{@const ${e}}`), RUNES, [
	'a = 1, b = 2', 'a = 1, 2', '{ a } = o, y', 'a = (1), (2)', 'a = (1, 2), 3'
]);
errors('const-sequence-legacy', ['const.sequence'], 'const_tag_invalid_expression', (e) => inIf(`{@const ${e}}`), LEGACY, ['a = 1, b = 2']);
add('const-sequence-valid', ['const.sequence'], 'initializers with a sequence expression in parentheses, in a call and in an array',
	inIf('{@const a = (1, 2)}{@const b = ((1, 2))}{@const c = [1, 2]}{@const d = o(1, 2)}{@const e = (1, o).s}{@const f = /* c */ (1, 2)}{a}{b}{c}{d}{e}{f}'), RUNES, null);
add('const-sequence-ts-valid', ['const.sequence', 'sec-typescript-erasure'], 'a sequence expression in parentheses in a TypeScript wrapper',
	inIf('{@const a = (1, 2) as number}{a}'), RUNES, null, { ts: true });

// ---- const tags: cycles
const CYCLE = '{@const a = b}{@const b = a}{a}';
errors('const-cycle', ['const.cycle'], 'const_tag_cycle', (e) => e, LEGACY, [
	inIf('{@const a = a}'),
	inIf('{@const a = b}{@const b = c}{@const c = a}'),
	inIf('{@const x = b}{@const b = c}{@const c = b}'),
	inIf('{@const a = () => b}{@const b = a}'),
	inIf('{@const { a, x } = b}{@const b = x}'),
	inIf('{@const a = b.a}{y}{@const b = { a }}'),
	`{#if o}{:else}${CYCLE}{/if}`,
	`{#each [1] as i}${CYCLE}{/each}`,
	`{#each [1] as i}{i}{:else}${CYCLE}{/each}`,
	`{#await o then v}${CYCLE}{:catch e}{e}{/await}`,
	`{#key o}${CYCLE}{/key}`,
	`{#snippet q()}${CYCLE}{/snippet}`,
	`<C>${CYCLE}</C>`,
	`<C><svelte:fragment slot="x">${CYCLE}</svelte:fragment></C>`,
	`<C><p slot="x">${CYCLE}</p></C>`,
	`{#if y}y{:else if o}${CYCLE}{/if}`,
	`{#await o}${CYCLE}{:then v}{v}{/await}`,
	`{#await o then v}{v}{:catch e}${CYCLE}{/await}`,
	`<svelte:component this={C}>${CYCLE}</svelte:component>`,
	`<C><svelte:element this={'p'} slot="x">${CYCLE}</svelte:element></C>`
]);
const ACYCLIC = [
	'{@const a = b}{@const b = y}{a}', '{@const a = (b) => b}{@const b = a}{b}', '{@const a = o.b}{@const b = { a }}{b}',
	'{@const a = b}{#if a}{@const b = a}{b}{/if}'
];
add('const-cycle-valid', ['const.cycle'],
	'const tags without a cycle: a chain, a parameter and a property with the name of another const tag, and a const tag of a nested fragment',
	ACYCLIC.map(inIf).join('\n').replace('{@const a = b}{#if a}', '{@const a = y}{#if a}'), LEGACY, null);
add('const-cycle-runes', ['const.cycle'], 'in runes mode a cycle of const tags is not an early error', inIf(CYCLE), RUNES, null);

// ---- const tags: placement
const A = '{@const a = 1}{a}';
errors('const-placement', ['const.placement'], 'const_tag_invalid_placement', (e) => e, LEGACY, [
	A,
	`<p>${A}</p>`,
	`{#if o}<p>${A}</p>{/if}`,
	`<svelte:element this={'p'}>${A}</svelte:element>`,
	`<svelte:head>${A}</svelte:head>`,
	`{#if o}<svelte:self>${A}</svelte:self>{/if}`,
	`<C><p slot="x"><b>${A}</b></p></C>`,
	`<C><p {...o}>${A}</p></C>`,
	`<slot>${A}</slot>`,
	`<C><slot slot="x">${A}</slot></C>`,
	`<C><svelte:self slot="x">${A}</svelte:self></C>`
]);
errors('const-placement-runes', ['const.placement'], 'const_tag_invalid_placement', (e) => e, RUNES, [
	A, `<p>${A}</p>`, `<svelte:element this={'p'}>${A}</svelte:element>`, `<svelte:head>${A}</svelte:head>`
]);
const HOMES = [
	`{#if o}${A}{:else if y}${A}{:else}${A}{/if}`,
	`{#each [1] as i}${A}{:else}${A}{/each}`,
	`{#await o}${A}{:then v}${A}{:catch e}${A}{/await}`,
	`{#key o}${A}{/key}`,
	`<C>${A}</C>`,
	`<C><svelte:fragment slot="x">${A}</svelte:fragment></C>`,
	`<C><p slot="x">${A}</p></C>`,
	`<C><svelte:element this={'p'} slot="x">${A}</svelte:element></C>`,
	`<svelte:component this={C}>${A}</svelte:component>`,
	`<svelte:boundary>${A}</svelte:boundary>`,
	`{#snippet q()}${A}{/snippet}`
];
add('const-placement-valid', ['const.placement'], 'const tags in every fragment where they are allowed', HOMES.join('\n'), LEGACY, null);
add('const-placement-runes-valid', ['const.placement'], 'const tags in every fragment where they are allowed, in runes mode', HOMES.join('\n'), RUNES, null);

// ---- snippet parameters
errors('snippet-rest', ['snippet.rest-parameter'], 'snippet_invalid_rest_parameter', (e) => `{#snippet q(${e})}x{/snippet}`, RUNES, [
	'...a', 'a, ...b', '{ a }, ...[b]'
]);
errors('snippet-rest-legacy', ['snippet.rest-parameter'], 'snippet_invalid_rest_parameter', (e) => `{#snippet q(${e})}x{/snippet}`, LEGACY, ['...a']);
errors('snippet-rest-ts', ['snippet.rest-parameter'], 'snippet_invalid_rest_parameter', (e) => `{#snippet q(${e})}x{/snippet}`, RUNES, ['...a: any[]'], { ts: true });
add('snippet-rest-valid', ['snippet.rest-parameter'], 'rest elements in the pattern of a parameter and spread elements in a default value',
	['', 'a', '{ a, ...b }', '[a, ...b]', 'a, { b: [...c] }', 'a = [...o]'].map((e, i) => `{#snippet q${i}(${e})}x{/snippet}`).join('\n'), RUNES, null);

// ---- HTML tags in custom renderer components
const HTML = 'html-tag.custom-renderer';
const enabled = { ...RUNES, experimental: { customRenderer: true } };
const attr = '<svelte:options customRenderer="./renderer.js" />\n';
add('html-error-option', [HTML], 'an HTML tag, with a renderer module named by the compile option', '{@html o}', { ...RUNES, experimental: { customRenderer: 'renderer' } }, 'incompatible_with_custom_renderer');
add('html-error-nested', [HTML], 'an HTML tag in an element of a snippet block, with a renderer module named by the compile option',
	'{#snippet q()}<box>{@html o}</box>{/snippet}', { ...RUNES, experimental: { customRenderer: 'renderer' } }, 'incompatible_with_custom_renderer');
add('html-error-attribute', [HTML], 'an HTML tag in a component whose svelte:options names a renderer module', attr + '{#if o}{@html o}{/if}', enabled, 'incompatible_with_custom_renderer');
add('html-valid-dom', [HTML], 'HTML tags in a component that renders to the DOM, with the feature enabled', '{@html o}\n{#if o}<p>{@html o}</p>{/if}', enabled, null);
const named = { ...RUNES, experimental: { customRenderer: () => 'renderer' } };
add('html-error-function', [HTML], 'an HTML tag, with a renderer module that the function of the compile option returns', '{@html o}', named, 'incompatible_with_custom_renderer');
add('html-valid-function', [HTML], 'an HTML tag, when the function of the compile option returns null', '{@html o}', { ...RUNES, experimental: { customRenderer: () => null } }, null);
add('html-valid-null', [HTML], 'an HTML tag in a component whose svelte:options replaces the renderer module of the compile option by null',
	'<svelte:options customRenderer={null} />\n{@html o}', named, null);

// ---- white space after `{`
const BLOCK = 'block_unexpected_character';
const SPECIAL = ['render.special.opening-whitespace'];
errors('space-render', SPECIAL, BLOCK, (e) => `${SNIPPET}\n${e}`, RUNES, ['{ @render s(1)}', '{\n\t@render s(1)}']);
errors('space-render-legacy', SPECIAL, BLOCK, (e) => `${SNIPPET}\n${e}`, LEGACY, ['{ @render s(1)}', '{\t@render s(1)}']);
errors('space-special', SPECIAL, BLOCK, (e) => e, RUNES, ['{ @html o}', '{\u00a0@html o}', '{#if o}{ @const a = 1}{/if}', '{ @debug o}']);
add('space-special-legacy', SPECIAL, 'white space between { and @ in HTML, const and debug tags in legacy mode',
	'{ @html o}\n{\n@html o}\n{#if o}{ @const a = 1}{a}{/if}\n{\t@debug o}', LEGACY, null);
add('space-none', [...SPECIAL, 'snippet.opening-whitespace'], 'no white space after { in runes mode',
	`${SNIPPET}\n{@render s(1)}\n{@html o}\n{#if o}{@const a = 1}{a}{/if}\n{@debug o}`, RUNES, null);
errors('space-snippet', ['snippet.opening-whitespace'], BLOCK, (e) => e, RUNES, ['{ #snippet q()}x{/snippet}', '{\n#snippet q()}x{/snippet}']);
add('space-snippet-closing', ['snippet.opening-whitespace'], 'white space between { and / of a snippet block in runes mode',
	'{#snippet q()}x{ /snippet}\n{#snippet r()}x{\n/snippet}', RUNES, null);
add('space-snippet-legacy', ['snippet.opening-whitespace'], 'white space in the opening and closing tag of a snippet block in legacy mode',
	'{ #snippet q()}x{ /snippet}', LEGACY, null);

/* ------------------------------------------------------------------ the inputs of the model */

/** The expressions of a fragment. @param {any} v @param {any[]} [out] @returns {any[]} */
function expressions(v, out = []) {
	if (Array.isArray(v)) v.forEach((x) => expressions(x, out));
	else if (v && typeof v === 'object') {
		if (v.kind === 'expression' && v.span && typeof v.text === 'string') out.push(v);
		else Object.values(v).forEach((x) => expressions(x, out));
	}
	return out;
}

/** Adds the facts of a parenthesized expression, which has no entry of its own in the tables of
 *  convert.js for a render tag and a fragment with comments: those of the longest entry in the
 *  parentheses, and the shape `paren` for each pair, so that the model removes the parentheses.
 *  @param {any} c @param {any} input */
function rekey(c, input) {
	const has = (/** @type {any[]} */ table, /** @type {any} */ f) => table.some((e) => e.kind === f.kind && e.span.start === f.span.start && e.span.stop === f.span.stop);
	for (const f of expressions(input.component.fragment)) {
		for (const table of [input.syntax.fragments, input.static.bound]) {
			if (has(table, f)) continue;
			const best = table
				.filter((/** @type {any} */ e) => e.kind === f.kind && e.span.start >= f.span.start && e.span.stop <= f.span.stop &&
					/^[\s(]*$/.test(f.text.slice(0, e.span.start - f.span.start)) && /^[\s)]*$/.test(f.text.slice(e.span.stop - f.span.start)))
				.sort((/** @type {any} */ a, /** @type {any} */ b) => b.span.stop - b.span.start - (a.span.stop - a.span.start))[0];
			if (table !== input.syntax.fragments) {
				if (best) table.push({ ...best, span: f.span });
				continue;
			}
			if (!best) throw new Error(`${c.name}: no facts for ${f.text}`);
			for (let e = f; !has(table, e); ) {
				const m = /^\((\s*)([^]*?)\s*\)$/.exec(e.text);
				if (!m) throw new Error(`${c.name}: no parentheses around ${e.text}`);
				const start = e.span.start + 1 + m[1].length;
				const inner = { kind: e.kind, span: { start, stop: start + m[2].length }, text: m[2] };
				table.push({ ...best, span: e.span, shape: { paren: { expr: inner } } });
				e = inner;
			}
		}
	}
}

/** A callee that is an optional chain in parentheses, `(f?.call)()`. A ChainExpression has the span of its
 *  outermost operation, so the tables of tools/lean-check have one entry for both and lose the chain. The
 *  parentheses end the chain: here the chain is the fragment with them, and its expression the fragment
 *  without them. @param {any} input @param {string} text */
function chains(input, text) {
	const table = input.syntax.fragments;
	const entry = (/** @type {any} */ f) => table.find((/** @type {any} */ e) => e.kind === f.kind && e.span.start === f.span.start && e.span.stop === f.span.stop);
	/** The span of `f` with the parentheses around it, if any. @param {any} f */
	const parens = (f) => {
		const pre = /\(\s*$/.exec(text.slice(0, f.span.start));
		const post = /^\s*\)/.exec(text.slice(f.span.stop));
		return pre && post ? { start: pre.index, stop: f.span.stop + post[0].length } : null;
	};
	/** Whether the outermost operation of `f` is part of an optional chain. @param {any} f @returns {boolean} */
	const inChain = (f) => {
		const shape = entry(f)?.shape;
		const op = shape?.member ?? shape?.call;
		if (!op) return false;
		const next = op.object ?? op.callee;
		return op.optional || (parens(next) === null && inChain(next));
	};
	for (const e of [...table]) {
		const callee = e.shape.call?.callee;
		const span = callee && parens(callee);
		if (!span || !inChain(callee)) continue;
		const chain = { ...callee, span, text: text.slice(span.start, span.stop) };
		if (!entry(chain)) table.push({ ...entry(callee), span, shape: { optionalChain: { expr: callee } } });
		e.shape = { call: { ...e.shape.call, callee: chain } };
	}
}

/** The parser of the reference implementation reports some of the errors, and then gives no tree. The
 *  facts about the fragments of such a source are those of a text of the same length in which each
 *  fragment is at the same position: an expression tag in place of a render, debug or const tag, and the
 *  tag without white space after `{`. @param {string} source */
function substitute(source) {
	const blank = (/** @type {string} */ s) => '{' + ' '.repeat(s.length - 1);
	return source
		.replace(/\{([\s]+)([@#]\w+)/g, '{$2$1')
		.replace(/\{@(render|debug)(?= (?!s\(1\)\}))/g, blank)
		.replace(/\{@const (\w+|\{ a \}) = (?=[^{}]*,)/g, blank);
}

/** The inputs of `check-template-tags`: the fields of `check-unified`, as tools/lean-check/unified-run.js
 *  computes them. @param {typeof cases} list */
async function inputsOf(list) {
	const convs = list.map((c) => {
		try {
			return { ...convert(c.source, c.co), text: c.source };
		} catch {
			const text = substitute(c.source);
			return { ...convert(text, c.co), text };
		}
	});
	const items = list.map((c, i) => {
		const it = astItem(c.source, { fragments: convs[i].syntax.fragments });
		return { ...it, declarations: declarations(c.source, it) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	return list.map((c, i) => {
		if (!asts[i].ok) throw new Error(`${c.name}: the model finds a syntax error: ${JSON.stringify(asts[i].error)}`);
		const { text, ...base } = convs[i];
		const co = { filename: FILENAME, ...c.co };
		let input = { ...base, component: asts[i].component };
		const sheets = input.component.styles.map((/** @type {any} */ s) => s.sheet);
		input = codesInput(input, text, co, { filename: FILENAME, warnings: WARNINGS });
		input.component.styles.forEach((/** @type {any} */ s, /** @type {number} */ k) => (s.sheet = sheets[k]));
		// codes.js gives a TypeScript-only wrapper no shape; convert.js does
		const key = (/** @type {any} */ f) => `${f.kind}:${f.span.start}:${f.span.stop}`;
		const wrappers = new Map(base.syntax.fragments.filter((/** @type {any} */ f) => f.shape.tsWrapper).map((/** @type {any} */ f) => [key(f), f.shape]));
		input.syntax = { ...input.syntax, fragments: input.syntax.fragments.map((/** @type {any} */ f) => (wrappers.has(key(f)) ? { ...f, shape: wrappers.get(key(f)) } : f)) };
		rekey(c, input);
		chains(input, text);
		const { es } = extInput(input, text);
		const ax = a11yExtras(input.component, co, A11Y);
		return { ...input, es, renderer: ax.renderer, text: ax.text, filtered: [...new Set([...(input.filtered ?? []), ...ax.filtered])], side: sideTable(c.source) };
	});
}

/** @param {any[]} inputs @returns {any[]} */
function model(inputs) {
	const res = spawnSync(BIN, ['check-template-tags'], { cwd: ROOT, input: JSON.stringify(inputs), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	return JSON.parse(res.stdout);
}

const inputs = await inputsOf(cases);
const outs = model(inputs);

/** The hypothesis `Input` of html_custom_renderer_iff: the mode `check` of package 22-custom-renderers-02
 *  builds an input for which it holds (`mkInput_input`) from the same compile options, and gives the
 *  renderer module (`moduleOf`). The theorem and the diagnostics of `check-template-tags` must agree with
 *  it. */
function verifyHtml() {
	const ks = cases.map((_, k) => k).filter((k) => cases[k].spec.includes(HTML));
	const list = ks.map((k) => {
		const { renderer, ...input } = /** @type {any} */ (inputs[k]);
		return { ...input, mode: 'check' };
	});
	const res = spawnSync(BIN, ['elements-pkg-22-custom-renderers-02'], { cwd: ROOT, input: JSON.stringify(list), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	JSON.parse(res.stdout).forEach((/** @type {any} */ r, /** @type {number} */ i) => {
		const c = cases[ks[i]];
		if (r.error) throw new Error(`${c.name}: ${r.error}`);
		const named = typeof r.module === 'object' && r.module?.module !== undefined;
		if (named !== (c.want === 'incompatible_with_custom_renderer')) throw new Error(`${c.name}: the renderer module is ${JSON.stringify(r.module)}`);
		if (JSON.stringify(r.diagnostics) !== JSON.stringify(outs[ks[i]].diagnostics)) throw new Error(`${c.name}: the diagnostics of the two commands differ`);
	});
}
verifyHtml();

/* ------------------------------------------------------------------ the tests */

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	const codes = (/** @type {string} */ severity) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === severity).map((/** @type {any} */ d) => d.code);
	const errs = [...new Set(codes('error'))];
	if (errs.length > 1) throw new Error(`${c.name}: several codes: ${errs}`);
	if ((errs[0] ?? null) !== c.want) throw new Error(`${c.name}: the model gives ${errs[0] ?? 'no error'}`);
	// the hypotheses of render_opening_whitespace, special_opening_whitespace and snippet_opening_whitespace
	for (const s of r.openings) if (!s.alone || s.space === null) throw new Error(`${c.name}: ${JSON.stringify(s)}`);
	if ((c.want === BLOCK) !== (r.openings.some((/** @type {any} */ s) => s.space > 0) && !(r.mode === 'legacy' && !c.source.includes('@render')))) throw new Error(`${c.name}: white space`);
	stats[c.want ?? 'compile'] = (stats[c.want ?? 'compile'] ?? 0) + 1;
	const co = JSON.stringify(c.co, (_, v) => (typeof v === 'function' ? `@@${v}@@` : v)).replace(/"@@(.*?)@@"/g, '$1');
	const options = `\tcompileOptions: ${co},\n`;
	const result = c.want
		? `\tkind: 'compile-error',\n${options}\terror: { code: '${c.want}' }\n`
		: `\tkind: 'compile',\n${options}\twarnings: ${JSON.stringify(codes('warning').sort())}\n`;
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the static semantics\n` +
			`// (formal/lean, Annex D, \`check-template-tags\`; mode ${r.mode}). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n${result}});\n`
	);
});
if (files.size !== 2 * cases.length) throw new Error('two cases have the same name');

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`90-formal-pkg-${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: cases.length, ...stats }, null, 1));
}
