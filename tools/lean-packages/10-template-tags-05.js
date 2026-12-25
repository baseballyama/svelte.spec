#!/usr/bin/env node
/**
 * Generates the conformance tests of tests/suite/90-formal-pkg-10-template-tags-05 from the Lean model
 * of formal/lean/SvelteStatic/Pkg10TemplateTags05*.lean (Annex D.5): the early errors of snippet props
 * (snippet.props.conflict, snippet.props.shadowing, snippet.props.let-conflict), the runes in the
 * initializers of const tags and declaration tags, the mode, `await` and the placement of declaration
 * tags, and `state_referenced_locally` for their bindings.
 *
 *   node tools/lean-packages/10-template-tags-05.js [--check] [--model <svelte-model>]
 *
 * Every rejected form has a test of its own (`*-error-*`), because compilation stops at the first error;
 * the accepted forms of a requirement are together in one component (`*-valid*`). The outcome of each
 * test is the output of `pkg-10-template-tags-05`; that of the `textarea` test is the code that
 * `ast-int` gives. The script fails if a hypothesis of the theorems does not hold for an input
 * (`Ready`, `Tagged`, a missing syntax tree), if the model reports several codes for one source (the
 * specification does not order early errors), or if the outcome is not the one that the case states.
 *
 * Not generated: a text node that consists of `&nbsp;`, a form feed or another code point that
 * `String.prototype.trim` removes and snippet.props.conflict does not name, next to a snippet
 * `children`: the reference accepts it (Annex F, sec-annex-f-snippet-conflict-nbsp). A read in an
 * argument of `$inspect` in an expression tag, an attribute or, below a nested fragment, a const tag
 * (`{let v = $state.raw(1)}{$inspect(v)}`): 5.59.2 gives `state_referenced_locally`, which
 * decl.warn.referenced-locally and state.warn.referenced-locally-inspect exclude. A read before the
 * declaration tag in source order: implementation-defined (sec-annex-e-04-state).
 *
 * The component of each input is the abstract syntax that the model constructs from its own parse of the
 * source text; the syntax trees of the JavaScript are those of `svelte/compiler` `parse`.
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * `--model` or SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';

const KEY = '10-template-tags-05';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
if (args.includes('--model')) process.env.SVELTE_MODEL_BIN = args[args.indexOf('--model') + 1];

// after SVELTE_MODEL_BIN is set: front.js reads it when it is loaded
const { convert } = await import('../lean-check/convert.js');
const { astItem, runAst, BIN } = await import('../lean-syntax/front.js');
const { codesInput, warningCodes } = await import('../lean-check/codes.js');
const { extInput, cpMap, esConverter } = await import('../lean-check/es.js');
const { a11yCodes, a11yExtras } = await import('../lean-check/a11y.js');
const { sideTable, declarations } = await import('../lean-check/unified.js');

const WARNINGS = warningCodes(ROOT);
const A11Y = a11yCodes(path.join(ROOT, 'formal/lean'));
const FILENAME = '/main.svelte';

/* ------------------------------------------------------------------ the cases */

/** `want` is an error code, or the number of warnings `state_referenced_locally`.
 *  @type {{ name: string, spec: string[], description: string, source: string, co: any, want: string | number, tagged?: boolean }[]} */
const cases = [];
const RUNES = { runes: true };
const LEGACY = { runes: false };
/** A component in the mode of its content. */
const AUTO = {};
const SCRIPT = `<script>\n\timport C from './C.svelte';\n\tlet o = { s: 1 }, y = 1;\n</script>\n\n`;
/** @param {string} name @param {string} spec @param {string} description @param {string} body @param {any} co @param {string | number} want @param {string} [script] */
function add(name, spec, description, body, co, want, script = SCRIPT) {
	cases.push({ name, spec: [spec], description, source: `${script}${body}\n`, co, want });
}
/** One test for each of `forms`. @param {string} group @param {string} spec @param {string} code @param {any} co @param {string[]} forms @param {string} [script] */
function errors(group, spec, code, co, forms, script) {
	forms.forEach((body, i) => {
		add(`${group}-error-${String(i + 1).padStart(2, '0')}`, spec, `${code}: ${body.replace(/\n/g, '\\n').replace(/\t/g, '\\t')}`, body, co, code, script);
	});
}

// ---- snippet props
const KIDS = '{#snippet children()}k{/snippet}';
errors('conflict', 'snippet.props.conflict', 'snippet_conflict', RUNES, [
	`<C>${KIDS}y</C>`,
	`<C>{y}${KIDS}</C>`,
	`<C>${KIDS}<p>y</p></C>`,
	`<C>{const a = 1}${KIDS}</C>`,
	`<C>{@const a = 1}${KIDS}</C>`,
	`<p><svelte:component this={C}>${KIDS}y</svelte:component></p>`,
	`{#if y}<svelte:self>${KIDS}y</svelte:self>{/if}`,
	`<C>{@debug y}${KIDS}</C>`,
	`<C>${KIDS}{@html y}</C>`,
	`<C>{#if y}{/if}${KIDS}</C>`,
	`<C><C />${KIDS}</C>`
]);
errors('conflict-legacy', 'snippet.props.conflict', 'snippet_conflict', LEGACY, [
	`<C><div slot="x">y</div>${KIDS}</C>`,
	`<C><svelte:element this={'p'} slot="x">y</svelte:element>${KIDS}</C>`,
	`<C>${KIDS}<C slot="x" /></C>`,
	`<C>${KIDS}<svelte:fragment slot="x">y</svelte:fragment></C>`
]);
add('conflict-valid', 'snippet.props.conflict',
	'a snippet children next to comments, white space (also from character references) and other snippets, in elements inside the component, and other content next to a snippet with another name',
	[`<C> \n\t&#32;&#9;&#13;<!-- c -->${KIDS}{#snippet q()}q{/snippet}</C>`, `<C>{#snippet q()}q{/snippet}y</C>`, `<C><C>${KIDS}</C>y</C>`, `<p>${KIDS}y</p>`].join('\n'), RUNES, 0);
add('conflict-preserve', 'snippet.props.conflict', 'white space next to a snippet children, with preserveWhitespace',
	`<C>\n\t${KIDS}\n</C>`, { ...RUNES, preserveWhitespace: true }, 0);

const Q = '{#snippet y()}q{/snippet}';
errors('shadowing', 'snippet.props.shadowing', 'snippet_shadowing_prop', RUNES, [
	`<C y={1}>${Q}</C>`, `<C y="1">${Q}</C>`, `<C {y}>${Q}</C>`, `<C bind:y>${Q}</C>`, `<o.C y>{#snippet q()}q{/snippet}${Q}</o.C>`, `<C children={y}>${KIDS}</C>`
], SCRIPT.replace('y = 1', 'y = $state(1)'));
add('shadowing-valid', 'snippet.props.shadowing',
	'a snippet with the name of a spread property, of an on: directive, of an attribute of another element, and of an attribute of svelte:component',
	[`<C {...o}>{#snippet s()}q{/snippet}</C>`, `<C on:y={() => {}}>${Q}</C>`, `<C y={1}><C>${Q}</C></C>`, `<svelte:component this={C} y={1}>${Q}</svelte:component>`, `{#if y}<svelte:self y={1}>${Q}</svelte:self>{/if}`].join('\n'), LEGACY, 0);

errors('let', 'snippet.props.let-conflict', 'let_directive_snippet_conflict', LEGACY, [
	`<C let:x>${KIDS}</C>`, `<svelte:component this={C} let:x={z}>${KIDS}</svelte:component>`, `{#if y}<svelte:self let:x>${KIDS}</svelte:self>{/if}`
]);
add('let-valid', 'snippet.props.let-conflict', 'a let: directive with a snippet of another name, and with a slot attribute',
	[`<C let:x>{#snippet q()}q{/snippet}{x}</C>`, `<C><C slot="a" let:x>${KIDS}</C></C>`].join('\n'), LEGACY, 0);

// ---- runes in the initializers
/** @type {[string, string][]} */
const REJECTED = [
	['$props()', 'props_invalid_placement'], ['$props.id()', 'props_id_invalid_placement'], ['$bindable()', 'bindable_invalid_location'],
	['$effect(() => {})', 'effect_invalid_placement'], ['$effect.pre(() => {})', 'effect_invalid_placement']
];
const STATE = ['$state(0)', '$state.raw(0)', '$derived(1)', '$derived.by(() => 1)'];
/** Rejected in the instance script, too. @type {[string, string][]} */
const SAME = [['$host()', 'host_invalid_placement'], ['1 + $state(0)', 'state_invalid_placement'], ['$effect.tracking(1)', 'rune_invalid_arguments'], ['() => $props()', 'props_invalid_placement'], ['$inspect.trace()', 'inspect_trace_invalid_placement'],
	['[$derived(y)]', 'state_invalid_placement'], ['() => $state.raw(0)', 'state_invalid_placement'], ['$derived.by(() => 1)()', 'state_invalid_placement'], ['$inspect()', 'rune_invalid_arguments_length'], ['() => $effect.pre(() => {})', 'effect_invalid_placement'], ['$state.snapshot($bindable())', 'bindable_invalid_location']];
/** The other places that IsValidStateRunePlacement accepts, and a function whose body has its own declaration. */
const INSIDE = ['class { a = $state(0); constructor() { this.b = $derived(1); } }', '() => { let z = $state(0); return () => z; }', '() => { $effect(() => {}); }'];
const FREE = ['$state.snapshot(o)', '$state.eager(y)', '$effect.tracking()', '$effect.pending()', '$effect.root(() => {})', '$inspect(y)', '$inspect(y).with(() => {})'];
/** @param {string} group @param {string} spec @param {(e: string) => string} wrap @param {[string, string][]} list */
const runes = (group, spec, wrap, list) =>
	list.forEach(([e, code], i) => add(`${group}-error-${String(i + 1).padStart(2, '0')}`, spec, `${code}: ${wrap(e)}`, wrap(e), RUNES, code));
const inConst = (/** @type {string} */ e) => `{#if y}{@const a = ${e}}{/if}`;
const inDecl = (/** @type {string} */ e) => `{#if y}{const a = ${e}}{/if}`;
runes('const-runes', 'const.runes-in-initializer', inConst, [...STATE.map((e) => /** @type {[string, string]} */ ([e, 'state_invalid_placement'])), ...REJECTED, ...SAME]);
runes('decl-runes', 'decl.runes', inDecl, [...REJECTED, ...SAME]);
add('const-runes-valid', 'const.runes-in-initializer', 'the runes that are allowed in the initializer of a const tag', [...FREE, ...INSIDE].map(inConst).join('\n'), RUNES, 0);
add('decl-runes-valid', 'decl.runes', 'the runes that are allowed in the initializers of declaration tags',
	[...STATE, ...FREE, ...INSIDE].map(inDecl).join('\n') + '\n{let b = $state(0), c = $derived(b + 1)}{c}', RUNES, 0);
const host = { ...RUNES, customElement: true };
add('host-valid', 'decl.runes', '$host() in both tags of a custom element', `<svelte:options customElement="x-a" />\n${inConst('$host()')}${inDecl('$host()')}`, host, 0);
cases[cases.length - 1].spec.push('const.runes-in-initializer');

// ---- the mode
const TAG = '{const a = 1}{a}';
const NO = 'declaration_tag_no_legacy_mode';
errors('legacy-option', 'decl.legacy', NO, LEGACY, [`<p>${TAG}</p>`], '');
errors('legacy-attribute', 'decl.legacy', NO, AUTO, [`<svelte:options runes={false} />\n${TAG}`], '');
errors('legacy-label', 'decl.legacy', NO, AUTO, [TAG], '<script>\n\tl: for (const i of [1]) break l;\n</script>\n\n');
errors('legacy-export', 'decl.legacy', NO, AUTO, [`{#each [1] as i}${TAG}{/each}`], '<script>\n\texport let z;\n</script>\n\n');
errors('legacy-specifier', 'decl.legacy', NO, AUTO, [TAG], '<script>\n\tlet z;\n\texport { z };\n</script>\n\n');
errors('legacy-props', 'decl.legacy', NO, AUTO, [`{$$props.x}${TAG}`, `{$$restProps.x}${TAG}`], '');
add('legacy-valid', 'decl.legacy', 'declaration tags in an unmarked component without runes that exports a constant', `${TAG}{#if y}<p>${TAG}</p>{/if}`, AUTO, 0,
	'<script>\n\tlet y = 1;\n\texport const z = 1;\n</script>\n\n');

// ---- await
errors('await', 'decl.await.option', 'experimental_async', RUNES, [
	'{const a = await o}', '{let a = $derived(1 + (await o))}', '{#if y}{const { b } = { b: [await o] }}{/if}',
	'<svelte:boundary>{let a = 1, b = $state(await o)}</svelte:boundary>', '{const a = async () => { let d = $derived(await o); return d; }}'
]);
const AWAIT = ['{const a = await o}', '{let b = $derived(1 + (await o))}', '{const c = async () => await o}'];
add('await-valid', 'decl.await.option', 'await in an async function of a declaration tag, without the option', [AWAIT[2], '{const d = { async m() { return [await o]; } }}', '{let e = $derived.by(async () => await o)}'].join('\n'), RUNES, 0);
add('await-option-valid', 'decl.await.option', 'await in declaration tags with experimental.async', AWAIT.join('\n'), { ...RUNES, experimental: { async: true } }, 0);

// ---- the placement of declaration tags
const T = '{const x = 1}{x}';
const EVERYWHERE = [
	T, `<p>${T}</p>`, `<C>${T}</C>`, `<svelte:element this={'p'}>${T}</svelte:element>`, `<svelte:boundary>${T}</svelte:boundary>`,
	`<svelte:head>${T}<meta /></svelte:head>`, `<div><C><section>${T}</section></C></div>`, `{#if 1}${T}{:else if 2}${T}{:else}${T}{/if}`,
	`<svelte:component this={c}>${T}</svelte:component>`, `{#if 1}<svelte:self>${T}</svelte:self>{/if}`,
	`{#each [1] as i}${T}{:else}${T}{/each}`, `{#await 1}${T}{:then v}${T}{:catch e}${T}{/await}`, `{#key 1}${T}{/key}`, `{#snippet q()}${T}{/snippet}`
].join('\n');
// `Tagged` allows no script, so `C` is an unresolved name here
add('placement-valid', 'decl.placement', 'a declaration tag in every fragment in which tags are allowed', EVERYWHERE, RUNES, 0, '');
cases[cases.length - 1].tagged = true;
add('placement-unmarked-valid', 'decl.placement', 'a declaration tag in every fragment in which tags are allowed, in an unmarked component without runes', EVERYWHERE, AUTO, 0, '');
cases[cases.length - 1].tagged = true;
// not `Tagged`: elements with attributes, and the elements of Annex B
add('placement-other-valid', 'decl.placement', 'a declaration tag in elements with attributes, elements whose end tag can be omitted, slot elements, svelte:fragment, a title outside svelte:head and the snippets of svelte:boundary',
	[`<p class="a">${T}</p>`, `<C y={1}>${T}</C>`, `<ul><li>${T}<li>${T}</ul>`, `<select><option>${T}</option></select>`, `<table><tbody><tr><td>${T}</td></tr></tbody></table>`, `<slot>${T}</slot>`,
		`<C><svelte:fragment slot="a">${T}</svelte:fragment></C>`, `<svg><title>${T}</title></svg>`, `<svelte:boundary>{#snippet failed()}${T}{/snippet}</svelte:boundary>`].join('\n'), AUTO, 0);
errors('placement-title', 'decl.placement', 'title_invalid_content', RUNES, ['<svelte:head><title>{const x = 1}</title></svelte:head>'], '');
errors('placement-textarea', 'decl.placement', 'js_parse_error', RUNES, ['<textarea>a{y}{const x = 1}</textarea>']);

// ---- state_referenced_locally
const WARN = 'decl.warn.referenced-locally';
const D = '{let v = $state.raw(1)}';
/** One read of `v` in each. */
const READS = ['{const { [v]: n } = {}}', '{const n = class { a = v; }}', '{const n = class { static a = v; }}', '{const n = class { [v] = 1; }}', '{const n = `${v}`}', '{const n = v ? 1 : 2}',
	'{const n = (v.x = 1)}', '{const n = $inspect(1).with(v)}', '{const n = $state.raw(v)}', '{const n = $state({ a: v })}', '{const n = { v }}', '{const n = o[v]}', '{const n = $derived(v), m = v}'];
/** @param {string[]} l */
const named = (l) => l.map((s, i) => s.replace(/\b[nm]\b/g, (x) => x + i)).join('\n');
const SAME_PLACE = ['{const n = v}', '{const n = [v, v]}', '{let n = $state(v)}', '{let n = $state.snapshot(v)}', '{let n = $derived.by(v)}', '{const { n = v } = {}}'];
add('warn-root', WARN, 'reads in declaration tags of the root fragment, and in const tags in blocks, components and snippets',
	[D, named(SAME_PLACE), named(['{#if y}{@const n = v}{n}{/if}', '{#each [1] as i}<C>{@const n = v}{n}</C>{/each}', '{#snippet q()}{@const n = v}{n}{/snippet}'])].join('\n'), RUNES, SAME_PLACE.length + 1 + 3);
add('warn-reads', WARN, 'one read in each declaration tag: in patterns, class fields, computed keys, templates, member expressions, the callback of $inspect().with and arguments of $state',
	[D, named(READS)].join('\n'), RUNES, READS.length);
add('warn-reads-2', WARN, 'a read in a class static block and in the pattern of a destructuring assignment in declaration tags',
	[D, '{const n = class { static { v; } }}', '{const m = ([v] = [1])}'].join('\n'), RUNES, 2);
add('warn-parameter-none', WARN, 'a read in the default value of a parameter of a function in a declaration tag', `${D}{const n = (a = v) => a}`, RUNES, 0);
add('warn-const', WARN, 'const tags in every kind of fragment, with a binding of the root fragment',
	[D, named(['<C>{@const n = v}</C>', '<svelte:component this={C}>{@const n = v}</svelte:component>', '<svelte:boundary>{@const n = v}</svelte:boundary>', '{#if y}{:else}{@const n = v}{/if}', '{#key y}{@const n = v}{/key}', '{#each [1] as i}{:else}{@const n = v}{/each}',
		'{#await y}{@const n = v}{:then z}{@const m = v}{/await}', '{#if y}{const a = 1}{#if y}{const b = 2}{@const n = v}{/if}{/if}'])].join('\n'), RUNES, 9);
add('warn-kinds-2', WARN, 'reads of state with an argument that is a variable with a known value, a function or an operation, and of a destructured raw state variable',
	['{const q = 1}', named(['{let w = $state(q)}{const n = w}', '{let x = $state(() => 1)}{const n = x}', '{let z = $state(1 + 1)}{const n = z}', '{let { r } = $state.raw(o)}{const n = r}'])].join('\n'), RUNES, 4);
add('warn-kinds-none', WARN, 'reads of state with no argument, with an array, with an argument of a call, and of a destructured proxy',
	named(['{let w = $state()}{const n = w}', '{let x = $state([1])}{const n = x}', '{let z = $state(o.f())}{const n = z}', '{let { r } = $state({ r: 1 })}{const n = r}', '{const s = 1}{const n = s}', '{const t = $state.snapshot(o)}{const n = t}']), RUNES, 0);
add('warn-places', WARN, 'a declaration tag and the reads of its binding in the same fragment: svelte:element, svelte:boundary, svelte:head, a key block, the branches of an await block and the else branch of an each block',
	["<svelte:element this={'p'}>P</svelte:element>", '<svelte:boundary>P</svelte:boundary>', '<svelte:head>P<meta /></svelte:head>', '{#key y}P{/key}', '{#await y}P{:then z}P{:catch e}P{/await}', '{#each [1] as i}{:else}P{/each}'].join('\n').replaceAll('P', `${D}{const n = v}{n}`), RUNES, 8);
add('warn-functions-none', WARN, 'reads in functions of const tags and declaration tags, in patterns of const tags and each blocks, in keys, and in arguments of $inspect in declaration tags and const tags',
	[D, named(['{const n = function () { return v; }}', '{const n = class { m() { return v; } }}', '{const n = $derived([1, () => v])}', '{const n = $inspect(v)}', '{const n = $effect.root(() => v)}', '{#if y}{@const n = $inspect(v)}{/if}', '{#if y}{@const n = () => v}{/if}',
		'{#if y}{@const { n = v } = {}}{/if}', '{#if y}{@const { [v]: n } = {}}{/if}', '{#each [1] as { a = v }}{a}{/each}', '{#each [1] as i (v)}{i}{/each}']),
		`{#if y}${D}{@const g = () => v}{@const h = () => () => v}<button onclick={() => v}>x</button>{/if}`].join('\n'), RUNES, 0);
add('warn-kinds', WARN, 'reads of deriveds, of state with a primitive argument, of reassigned state and of a second declarator',
	['{const a = $derived(1), b = a}', '{const c = $derived.by(() => 1)}{const d = c}', '{let e = $state(1)}{const f = e}', '{let g = $state({})}{const h = g}<button onclick={() => (g = {})}>x</button>', '{#if y}{const { i } = $derived(o)}{const j = i}{/if}'].join('\n'), RUNES, 5);
add('warn-nested', WARN, 'a declaration tag and the reads of its binding in the same nested fragment: an element, a component, each branch of an if block, an each block and a snippet',
	['<p>P</p>', '<C>P</C>', '{#if y}P{:else}P{/if}', '{#each [1] as i}P{/each}', '{#snippet q()}P{/snippet}'].join('\n').replaceAll('P', `${D}{const n = v}{n}`), RUNES, 6);
add('warn-none', WARN, 'reads in expression tags, attributes, functions, arguments of $derived, declaration tags of nested fragments, and const tags of the fragment of a nested declaration tag; writes; state that is an object',
	[D, '{v}<p title={v}>{v}</p>', '{const a = () => v}{const b = $derived(v)}{const c = $derived.by(() => v)}', '{#if y}{const d = v}{d}{/if}<p>{const e = v}{e}</p>{#snippet q()}{const f = v}{f}{/snippet}', '{#if y}{let w = $state.raw(1)}{@const g = w}{g}{/if}', '{let u = $state(1)}<button onclick={() => u++}>{u}</button>{let h = $state({})}{const i = h}'].join('\n'), RUNES, 0);
add('warn-instance', WARN, 'reads of state, deriveds and props of the instance script in declaration tags and const tags',
	'{const a = s}{const b = d}{const c = p}{a}{b}{c}{#if s}{const e = s}{e}{@const f = d}{f}{/if}', RUNES, 0,
	'<script>\n\tlet s = $state(1);\n\tconst d = $derived(s);\n\tlet { p } = $props();\n\ts = 2;\n</script>\n\n');

/* ------------------------------------------------------------------ the syntax trees */

/** The nodes that the model keeps as `node`s and `esConverter` removes. */
const KEEP = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression', 'ExportDefaultDeclaration']);

/** A copy of an ESTree node in which the nodes to keep have another type, so that `esConverter`
 *  writes them as `node`s. @param {any} n @returns {any} */
function mark(n) {
	if (Array.isArray(n)) return n.map(mark);
	if (!n || typeof n !== 'object' || n instanceof RegExp) return n;
	/** @type {any} */
	const o = {};
	for (const k of Object.keys(n)) o[k] = k === 'metadata' || k === 'loc' ? undefined : mark(n[k]);
	if (KEEP.has(o.type)) {
		const inner = o.expression ?? o.declaration;
		return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner };
	}
	if (o.type === 'ExportNamedDeclaration' && o.declaration) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.declaration };
	return o;
}

/** Removes the prefix of `mark`. @param {any} t @returns {any} */
const unmark = (t) => JSON.parse(JSON.stringify(t).replaceAll('"type":"Keep:', '"type":"'));

const TEMPLATE = /^(Root|Fragment|Text|Comment|.*Tag|.*Block|Attribute|SpreadAttribute|.*Directive|RegularElement|Component|Svelte[A-Z].*|SlotElement|TitleElement)$/;

/** The value of a `let:` directive as a binding pattern (Annex B): `parse` gives an object or array
 *  literal. @param {any} n @returns {any} */
function patternOf(n) {
	if (n?.type === 'ObjectExpression') return { ...n, type: 'ObjectPattern', properties: n.properties.map(patternOf) };
	if (n?.type === 'ArrayExpression') return { ...n, type: 'ArrayPattern', elements: n.elements.map(patternOf) };
	if (n?.type === 'Property') return { ...n, value: patternOf(n.value) };
	if (n?.type === 'SpreadElement') return { ...n, type: 'RestElement', argument: patternOf(n.argument) };
	return n;
}

/** The syntax trees of the statements of the scripts and of every JavaScript fragment of the
 *  template of a component. @param {string} source */
function treesOf(source) {
	const ast = /** @type {any} */ (parse(source, { modern: true }));
	const { conv } = esConverter(cpMap(source));
	/** @type {any[]} */
	const trees = [];
	const js = (/** @type {any} */ n) => trees.push(unmark(conv(mark(n))));
	for (const s of [ast.module, ast.instance]) if (s) s.content.body.forEach(js);
	const visit = (/** @type {any} */ n) => {
		if (Array.isArray(n)) return void n.forEach(visit);
		if (!n || typeof n !== 'object' || typeof n.type !== 'string') return;
		if (n.type === 'BlockStatement' || !TEMPLATE.test(n.type)) return void js(n);
		if (n.type === 'ConstTag') {
			js(n.declaration.declarations[0].id);
			js(n.declaration.declarations[0].init);
			return;
		}
		if (n.type === 'DeclarationTag') return void js(n.declaration);
		if (n.type === 'LetDirective') return void (n.expression && js(patternOf(n.expression)));
		for (const k of Object.keys(n)) {
			if (['metadata', 'module', 'instance', 'css', 'options', 'comments', 'loc'].includes(k)) continue;
			// the name of a snippet block is in the abstract syntax
			if (n.type === 'SnippetBlock' && k === 'expression') continue;
			visit(n[k]);
		}
	};
	visit(ast.fragment);
	if (ast.options) visit(ast.options.attributes);
	return { ast, trees };
}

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

/** The inputs of `pkg-10-template-tags-05`: the fields of `check-unified`, as
 *  tools/lean-check/unified-run.js computes them, and `trees`; or the code of the syntax error that the
 *  model finds. @param {typeof cases} list */
async function inputsOf(list) {
	const convs = list.map((c) => {
		try {
			return convert(c.source, c.co);
		} catch {
			return null;
		}
	});
	const items = list.map((c, i) => {
		const it = astItem(c.source, { fragments: convs[i]?.syntax.fragments ?? [] });
		return { ...it, declarations: declarations(c.source, it) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	return list.map((c, i) => {
		if (!asts[i].ok) return { syntaxError: asts[i].error };
		const base = convs[i];
		if (!base) throw new Error(`${c.name}: the reference finds a syntax error and the model does not`);
		const co = { filename: FILENAME, ...c.co };
		let input = { ...base, component: asts[i].component };
		const sheets = input.component.styles.map((/** @type {any} */ s) => s.sheet);
		input = codesInput(input, c.source, co, { filename: FILENAME, warnings: WARNINGS });
		input.component.styles.forEach((/** @type {any} */ s, /** @type {number} */ k) => (s.sheet = sheets[k]));
		rekey(c, input);
		const { es } = extInput(input, c.source);
		const ax = a11yExtras(input.component, co, A11Y);
		return { ...input, es, trees: treesOf(c.source).trees, renderer: ax.renderer, text: ax.text, filtered: [...new Set([...(input.filtered ?? []), ...ax.filtered])], side: sideTable(c.source) };
	});
}

const inputs = await inputsOf(cases);
/** @type {any[]} */
const outs = (() => {
	const list = inputs.filter((/** @type {any} */ i) => !i.syntaxError);
	const res = spawnSync(BIN, ['pkg-10-template-tags-05'], { cwd: ROOT, input: JSON.stringify(list), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`model: ${res.stdout?.slice(0, 500)} ${res.stderr?.slice(0, 500)}`);
	const outputs = JSON.parse(res.stdout);
	return inputs.map((/** @type {any} */ i) => (i.syntaxError ? i : outputs.shift()));
})();

/* ------------------------------------------------------------------ the tests */

const LOCAL = 'state_referenced_locally';
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
/** The codes of diagnostics. @param {any[]} l @param {string} severity @returns {string[]} */
const codes = (l, severity) => l.filter((d) => d.severity === severity).map((d) => d.code);
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	/** @type {string[]} */
	let errs;
	/** @type {string[]} */
	let warnings = [];
	if (r.syntaxError) errs = [r.syntaxError.code ?? r.syntaxError];
	else {
		if (!r.ready || r.missingTrees.length) throw new Error(`${c.name}: ready ${r.ready}, no tree for ${r.missingTrees}`);
		if (c.tagged && !r.tagged) throw new Error(`${c.name}: the hypothesis Tagged of placement_accepted does not hold`);
		if (c.tagged && r.check.length) throw new Error(`${c.name}: ${r.check}`);
		errs = [...new Set([...codes(r.diagnostics, 'error'), ...codes(r.runes, 'error'), ...r.check])];
		const local = codes(r.local, 'warning');
		const other = codes(r.diagnostics, 'warning');
		if (!errs.length && other.filter((w) => w === LOCAL).length !== local.length) throw new Error(`${c.name}: check-unified gives another number of ${LOCAL}`);
		warnings = [...other.filter((w) => w !== LOCAL), ...local].sort();
	}
	if (errs.length > 1) throw new Error(`${c.name}: several codes: ${errs}`);
	const got = errs[0] ?? warnings.filter((w) => w === LOCAL).length;
	if (got !== c.want) throw new Error(`${c.name}: the model gives ${got}, the case states ${c.want}`);
	const key = errs[0] ?? 'compile';
	stats[key] = (stats[key] ?? 0) + 1;
	const options = Object.keys(c.co).length ? `\tcompileOptions: ${JSON.stringify(c.co)},\n` : '';
	const result = errs[0]
		? `\tkind: 'compile-error',\n${options}\terror: { code: '${errs[0]}' }\n`
		: `\tkind: 'compile',\n${options}\twarnings: ${JSON.stringify(warnings)}\n`;
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the static semantics\n` +
			`// (formal/lean, Annex D, \`${r.syntaxError ? 'ast-int' : 'pkg-10-template-tags-05'}\`${r.mode ? `; mode ${r.mode}` : ''}). Do not edit: regenerate.\n` +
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
