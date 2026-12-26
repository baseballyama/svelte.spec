#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-12-events-06) for the static rules of event
 * attributes and for the `on`-prefixed attributes of components (sec-event-attributes-static-semantics,
 * sec-event-attributes-early-errors, sec-event-attributes-warnings, sec-event-callback-props) from the
 * Lean models:
 *
 * - `svelte-model check-events` (`checkEvents`, formal/lean/SvelteStatic/Pkg12Events06.lean) gives the
 *   early error or the warnings of a component. The component of the input is the abstract syntax that the
 *   model constructs from its own parse of the source text (`svelte-model ast`); the answers of the
 *   JavaScript oracles come from tools/lean-check/convert.js. The abstract syntax of convert.js, when the
 *   reference parses the source text, must give the same result, otherwise the script fails.
 * - `svelte-model component-events` (`run`, formal/lean/SvelteRender/Pkg12Events06.lean) gives the
 *   rendered elements and texts of a program and the functions that each event calls.
 *
 * An error has a test of its own, because a test checks one error code. Valid forms are together.
 *
 *   node tools/lean-packages/12-events-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const KEY = '12-events-06';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();
/** @param {string} command @param {any} input */
const model = (command, input) =>
	JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));

// ---- static semantics ---------------------------------------------------------------------------

/** @typedef {{ name: string, spec: string[], template: string, description: string, options: any, script: string, module: string, ts: boolean }} Case */
/** @type {Case[]} */
const cases = [];
const RUNES = { runes: true };
const LEGACY = { runes: false };
/** Adds a case, in runes mode unless `options` says otherwise.
 * @param {string} name @param {string | string[]} spec @param {string} template @param {string} description
 * @param {any} [options] @param {{ script?: string, module?: string, ts?: boolean }} [more] */
const add = (name, spec, template, description, options = RUNES, { script = '', module = '', ts = false } = {}) =>
	cases.push({ name, template, options, spec: [spec].flat().map((s) => `event.${s}`), description, script, module, ts });

{
	const I = 'early.invalid-handler';
	for (const [key, attribute, what, options] of /** @type {Array<[string, string, string, any?]>} */ ([
		['no-value', 'onclick', 'no value'],
		['text', 'onclick="f()"', 'a quoted text'],
		['unquoted-text', 'onclick=f', 'an unquoted text', LEGACY],
		['empty', "onclick=''", 'an empty value', LEGACY],
		['mixed', 'onclick="a{f}"', 'a text and an expression'],
		['two', 'onclick="{f}{f}"', 'two expressions in quotation marks'],
		['space', 'onclick="{f} "', 'an expression and a space'],
		['two-unquoted-legacy', 'onclick={f}{f}', 'two unquoted expressions in legacy mode', LEGACY],
		['one-code-point', 'on\u{1F600}="x"', 'a text, for a name with one code point after "on"'],
		['any-name', 'on-x="x"', 'a text, for a name that is no event type', LEGACY]
	])) add(`invalid-${key}`, I, `<button ${attribute}>a</button>`, `An attribute whose name starts with "on" with ${what}`, options);
	add('invalid-svelte-element', I, "<svelte:element this={'b'} onclick=\"x\">a</svelte:element>", 'A text as the handler of svelte:element');
	add('invalid-custom-element', I, '<x-y onmyevent="x">a</x-y>', 'A text as the handler of a custom element', LEGACY);
	add('invalid-nested', I, '<Child>{#each [f] as g}{#if g}<p><button onclick>a</button></p>{/if}{/each}</Child>', 'An attribute without a value deep in blocks and the content of a component');
	add('invalid-shadow-root-slot', I, '<div><template shadowrootmode="open"><slot onclick="x"></slot></template></div>', 'A text on a slot element inside a template with shadowrootmode, which is a regular element');
	add('sequence-runes', I, '<button onclick={f}{f}>a</button>', 'In runes mode, two unquoted expressions have the error of an unquoted sequence');
	add('valid-names', [I, 'attr.case-sensitive', 'component.prop'], '<button on>a</button>\n<button on="x">a</button>\n<button ONCLICK="x">a</button>\n<button Onclick>a</button>\n<button oNclick="a{e}">a</button>\n<button data-onclick="x">a</button>\n<Child onclick="x" onfoo onbar="a{e}" on="" />\n<svelte:element this={\'b\'} OnClick="x">a</svelte:element>', 'Texts and no values for attributes named "on", with another case of the prefix, and of components');
	add('valid-legacy', [I, 'component.prop'], '<button onclick={f, f}>a</button>\n<slot onclick="x" onfoo />\n<svelte:component this={Child} onclick="x" onfoo />\n{#if e}<svelte:self onclick="x" />{/if}\n<Child onclick={f}{f} />', 'In legacy mode: a sequence expression as the handler, and texts on a slot element, svelte:component, svelte:self and a component', LEGACY);
	add('window-text', 'attr.case-sensitive', '<svelte:window ONCLICK={f} />', 'An attribute with another case of the prefix is no event attribute of svelte:window');
}
{
	const M = 'early.mixed';
	const error = (/** @type {string} */ key, /** @type {string} */ t, /** @type {string} */ what, /** @type {any} */ options = LEGACY) => add(`mixed-${key}`, M, t, what, options);
	error('same-element', '<button onclick={f} on:keydown={f}>a</button>', 'An event attribute and an on: directive on one element', RUNES);
	error('other-element', '<button on:click={f}>a</button>\n{#if e}<Child><button onclick={f}>a</button></Child>{/if}', 'An on: directive and, in a block and a component after it, an event attribute');
	error('name-on', '<button on={f}>a</button>\n<button on:click>a</button>', 'An event attribute named "on", and an on: directive without a value');
	error('svelte-element', "<svelte:element this={'b'} {onfoo}>a</svelte:element>\n{#snippet s()}<svelte:element this={'b'} on:click>a</svelte:element>{/snippet}", 'A shorthand event attribute and an on: directive on svelte:element', RUNES);
	error('quoted', '<button onclick="{f}">a</button>\n<button on:click={f}>a</button>', 'A quoted event attribute and an on: directive');
	const rest = '<button on:click={f}>a</button>';
	add('mixed-attributes-not-counted', [M, 'component.prop', 'attr.case-sensitive'], `<svelte:window onclick={f} />\n<svelte:document onclick={f} />\n<svelte:body onclick={f} />\n<Child onclick={f} />\n<svelte:component this={Child} onclick={f} />\n<slot onclick={f} />\n<button OnClick={f} ONCLICK="x">a</button>\n${rest}`, 'An on: directive next to event attributes of svelte:window, svelte:document, svelte:body, components and a slot element, and attributes with another case of the prefix', LEGACY);
	add('mixed-directives-not-counted', M, '<svelte:window on:click={f} />\n<svelte:document on:click={f} />\n<svelte:body on:click={f} />\n<Child on:click={f} />\n<svelte:component this={Child} on:click={f} />\n<button onclick={f}>a</button>', 'An event attribute next to on: directives of svelte:window, svelte:document, svelte:body and components', LEGACY);
	add('mixed-attributes-not-counted-runes', M, `<svelte:window onclick={f} />\n<Child onclick={f} />\n${rest}`, 'The same in runes mode');
}
{
	const G = 'warn.global-reference';
	const S = 'attr.shorthand';
	add('global-shorthand', [G, S], '<button {onclick}>a</button>\n<button { onclick }>a</button>\n<div><button onclick={onclick}>a</button></div>\n<svelte:element this={\'b\'} {onfoo}>a</svelte:element>', 'Shorthands and longhands of undeclared handlers');
	add('global-special', [G, S], '<svelte:window {onclick} {on} />\n<svelte:document {onclick} on={on} />\n<svelte:body {on} />', 'Undeclared handlers of svelte:window, svelte:document and svelte:body, also for an attribute named "on"');
	add('global-quoted', [G, 'attr.quoted'], '<button onclick="{onclick}">a</button>\n<button onclick=\'{onclick}\'>a</button>\n<svelte:window onclick="{onclick}" />', 'Quoted handlers are the same as unquoted ones');
	add('global-parentheses', G, '<button onclick={(onclick)}>a</button>\n<button onclick={(((onclick)))}>a</button>\n<button onclick="{( onclick )}">a</button>', 'Undeclared handlers in one and more parentheses');
	add('global-typescript', G, '<button onclick={onclick as any}>a</button>\n<button onclick={onclick!}>a</button>\n<button onclick={((onclick as any) satisfies any)}>a</button>\n<button {onkeydown}>a</button>', 'Undeclared handlers with TypeScript syntax around them, and one that is only a type', RUNES, { script: "\timport type { onkeydown } from './Child.svelte';\n", ts: true });
	add('global-other-expressions', [G, 'component.prop'], '<button onclick={onkeydown}>a</button>\n<button onclick={window.onclick}>a</button>\n<button onclick={onclick()}>a</button>\n<button onclick={() => onclick}>a</button>\n<button {on}>a</button>\n<svelte:element this={\'b\'} {on}>a</svelte:element>\n<button ONCLICK={ONCLICK}>a</button>\n<Child {onclick} onkeydown={onkeydown} />', 'No warning for other expressions, for an attribute named "on" of an element, for another case of the prefix, and for attributes of components');
	const t = '<button {onclick}>a</button>\n{#if e}<Child><button {onclick}>a</button></Child>{/if}\n<svelte:window {onclick} />';
	for (const [key, more, what, options] of /** @type {Array<[string, any, string, any?]>} */ ([
		['script', { script: '\tlet onclick = f;\n' }, 'the instance script'],
		['function', { script: '\tfunction onclick() {}\n' }, 'a function of the instance script'],
		['import', { script: "\timport onclick from './Child.svelte';\n" }, 'an import'],
		['module', { module: '\tconst onclick = () => {};\n' }, 'the module script'],
		['props', { script: '\tlet { onclick } = $props();\n' }, 'the props'],
		['reactive', { script: '\t$: onclick = f;\n' }, 'a reactive assignment', LEGACY]
	])) add(`declared-${key}`, [G, S], t, `No warning for a declaration in ${what}`, options, more);
	add('declared-inner', G, '<button {onclick}>a</button>', 'A declaration inside a function does not count', RUNES, { script: '\tfunction g() {\n\t\tlet onclick = f;\n\t\treturn onclick;\n\t}\n' });
	add('declared-template', G, '{#each [f] as onclick}<button {onclick}>a</button>{:else}<button {onkeydown}>a</button>{/each}\n{#each [f] as { onclick }, onkeydown}<p><button {onclick} {onkeydown}>a</button></p>{/each}\n{#snippet s(onclick)}<button {onclick}>a</button>{/snippet}\n{#if e}{@const onclick = f}<button {onclick}>a</button>{/if}\n{#await e then onclick}<button {onclick}>a</button>{/await}\n{#await e}a{:catch onclick}<button {onclick}>a</button>{/await}', 'Each items and indices, snippet parameters, const tags and await patterns count as declarations; the else fragment of an each block does not see the item');
	add('declared-template-outside', G, '{#each [f] as onclick}{onclick}{:else}<button {onclick}>a</button>{/each}\n{#snippet s(onclick)}{onclick}{/snippet}\n<button {onclick}>a</button>\n{#if e}{@const onclick = f}{onclick}{:else}<button {onclick}>a</button>{/if}\n{#await e then onclick}{onclick}{:catch}<button {onclick}>a</button>{/await}', 'Declarations of template constructs do not count outside of their fragments');
	add('declared-snippet-name', G, '{#snippet onclick()}a{/snippet}\n<button {onclick}>a</button>', 'A snippet counts as a declaration');
	add('declared-tag', G, '{#if e}{let onclick = f}<button {onclick}>a</button>{:else}<button {onclick}>a</button>{/if}\n<div>{const onclick = f, { onkeydown } = window}<p><button {onclick} {onkeydown}>a</button></p></div>\n<button {onclick}>{const onclick = f}{onclick}</button>', 'Declaration tags count as declarations in their fragment, which for a tag in the content of an element does not include the start tag of the element');
	add('declared-snippet-prop', G, '<Child>{#snippet onclick()}a{/snippet}<button {onclick}>a</button></Child>\n<button {onclick}>a</button>', 'A snippet in the content of a component counts as a declaration in this content only');
	add('boundary', [G, 'early.mixed'], '<svelte:boundary {onerror}><p>a</p></svelte:boundary>\n<button on:click={f}>a</button>', 'The attribute onerror of svelte:boundary is no event attribute: no warning, and no error for an on: directive next to it', LEGACY);
	add('declared-let', G, '<Child let:onclick><button {onclick}>a</button></Child>\n<Child><button slot="s" let:onclick {onclick}>a</button></Child>\n<Child><button slot="s" let:h={onclick} {onclick}>a</button></Child>', 'let: directives of the component around an element and of the element itself count as declarations', LEGACY);
	add('declared-let-hidden', G, '<Child let:onclick><button slot="s" {onclick}>a</button></Child>\n<Child let:onclick>{onclick}</Child>\n<button {onclick}>a</button>', 'The let: directives of a component do not count for the content of a named slot, nor outside of the component', LEGACY);
	add('declared-slot-element', G, '<slot {onclick} />\n<slot name="a" onkeydown={onkeydown} />', 'No warning for slot elements', LEGACY);
	add('ignored', G, '<!-- svelte-ignore attribute_global_event_reference -->\n<button {onclick}>a</button>\n<!-- svelte-ignore attribute_global_event_reference -->\n{#if e}<button {onclick}>a</button>{/if}\n<button {onclick}>a</button>', 'svelte-ignore comments suppress the warning for an element and for the content of a block');
}

/** @param {Case} c */
const source = (c) =>
	`${c.module ? `<script module${c.ts ? ' lang="ts"' : ''}>\n${c.module}</script>\n\n` : ''}<script${c.ts ? ' lang="ts"' : ''}>\n` +
	`\timport Child from './Child.svelte';\n\tlet e = '';\n\tfunction f() {}\n${c.script}</script>\n\n${c.template}\n`;

/** The parameters of a snippet block as the oracles of convert.js name them: `@SnippetParameters` matches
 * the parentheses too. @param {any} x @returns {any} */
function withoutParentheses(x) {
	if (Array.isArray(x)) return x.map(withoutParentheses);
	if (!x || typeof x !== 'object') return x;
	if (x.kind !== 'parameters' || !x.text.startsWith('(')) return Object.fromEntries(Object.entries(x).map(([k, v]) => [k, withoutParentheses(v)]));
	const [, before, inner] = /** @type {RegExpExecArray} */ (/^(\(\s*)([^]*?)\s*\)$/.exec(x.text));
	const start = x.span.start + before.length;
	return { ...x, text: inner, span: { start, stop: start + inner.length } };
}

const inputs = cases.map((c) => convert(source(c), c.options));
const parsed = await runAst(cases.map((c, k) => astItem(source(c), { fragments: inputs[k].syntax.fragments })), {
	command: { cmd: BIN, args: ['ast'], cwd: ROOT }
});
const outs = model('check-events', parsed.map((p, k) => {
	if (!p.ok) throw new Error(`${cases[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
	return { ...inputs[k], component: withoutParentheses(p.component) };
}));
const other = model('check-events', inputs);

/** @type {Record<string, number>} */
const stats = {};
const count = (/** @type {string} */ s) => (stats[s] = (stats[s] ?? 0) + 1);
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error || other[k].error) throw new Error(`${c.name}: ${r.error ?? other[k].error}`);
	const codes = (/** @type {any} */ x, /** @type {string} */ severity) =>
		x.diagnostics.filter((/** @type {any} */ d) => d.severity === severity).map((/** @type {any} */ d) => d.code).sort();
	const errors = [...new Set(codes(r, 'error'))];
	const warnings = codes(r, 'warning');
	const shown = (/** @type {any} */ x) => JSON.stringify([x.mode, codes(x, 'error'), codes(x, 'warning')]);
	if (shown(r) !== shown(other[k])) throw new Error(`${c.name}: the abstract syntax of convert.js gives ${shown(other[k])}, that of the model ${shown(r)}`);
	// the specification does not order early errors
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	count(errors[0] ?? (warnings.length ? `compile with ${[...new Set(warnings)].join(', ')}` : 'compile'));
	const options = `\tcompileOptions: ${JSON.stringify(c.options)},\n`;
	files.set(`${c.name}/main.svelte`, source(c));
	files.set(`${c.name}/Child.svelte`, '<p>child</p>\n');
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic, Annex D, \`check-events\`; mode ${r.mode}). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n` +
			(errors.length
				? `\tkind: 'compile-error',\n${options}\terror: { code: '${errors[0]}' }\n`
				: `\tkind: 'compile',\n${options}\twarnings: ${JSON.stringify(warnings)}\n`) +
			`});\n`
	);
});

// ---- programs with components -------------------------------------------------------------------

/** @param {any[]} acts */
const fn = (...acts) => ({ fn: { acts } });
const text = (/** @type {string} */ s) => ({ text: { s } });
const prop = (/** @type {string} */ p) => ({ prop: { p } });
const log = (/** @type {string} */ l) => ({ log: { l } });
const call = (/** @type {string} */ p) => ({ call: { p } });
const pass = (/** @type {string} */ p) => ({ pass: { p } });
const toggle = (/** @type {number} */ g) => ({ toggle: { g } });
const on = (/** @type {string} */ name, /** @type {any} */ src) => ({ attr: { name, src } });
const el = (/** @type {string} */ id, /** @type {any[]} */ attrs, /** @type {any[]} */ kids = []) => ({ el: { id, attrs, kids } });
const comp = (/** @type {string} */ name, /** @type {Record<string, any>} */ props = {}) => ({ comp: { name, props: Object.entries(props) } });
const show = (/** @type {string} */ p) => ({ show: { p } });
const ifb = (/** @type {number} */ g, /** @type {any[]} */ yes, /** @type {any[]} */ no = []) => ({ ifb: { g, yes, no } });
const def = (/** @type {string[]} */ declared, /** @type {any[]} */ body) => ({ declared, body });

/** @typedef {{ name: string, spec: string[], description: string, program: Array<[string, any]>, events: Array<[string, string]>, quoted?: boolean, noHtml?: boolean }} Run */
/** @type {Run[]} */
const runs = [
	{
		name: 'run-unused', spec: ['component.no-listener', 'component.prop'],
		description: 'Functions passed as on-prefixed props that a component ignores, destructured or not, are not called by events on its elements',
		program: [
			['App', def([], [el('a', [on('onclick', fn(log('App a')))], [comp('Ignore', { onclick: fn(log('passed click')), onping: fn(log('passed ping')), onclickcapture: fn(log('passed capture')) }), comp('None', { onclick: fn(log('passed to None')) })])])],
			['Ignore', def(['onclick'], [el('b', [on('onping', fn(log('own ping')))], [el('c', [])])])],
			['None', def([], [el('d', [])])]
		],
		events: [['b', 'click'], ['c', 'click'], ['c', 'ping'], ['d', 'click'], ['d', 'ping']]
	},
	{
		name: 'run-used', spec: ['component.no-listener', 'component.prop'],
		description: 'The component makes events call the prop: as an event attribute, in a handler of its own, by passing it to other code, and by spreading rest props',
		program: [
			['App', def([], [comp('Attribute', { onclick: fn(log('1')) }), comp('Handler', { onclick: fn(log('2')), onping: fn(log('2 ping')) }), comp('Other', { onclick: fn(log('3')) }), comp('Rest', { onclick: fn(log('4')), onping: fn(log('4 ping')), onclickcapture: fn(log('4 capture')) })])],
			['Attribute', def(['onclick'], [el('a', [on('onping', prop('onclick'))])])],
			['Handler', def(['onclick', 'onping'], [el('b', [on('onclick', fn(log('own'), call('onclick'), call('onping')))])])],
			['Other', def(['onclick'], [el('c', [on('onclick', fn(pass('onclick')))])])],
			['Rest', def(['onping'], [el('d', [{ rest: null }], [el('e', [])])])]
		],
		events: [['a', 'click'], ['a', 'ping'], ['b', 'click'], ['b', 'ping'], ['c', 'click'], ['e', 'click'], ['e', 'ping']]
	},
	{
		name: 'run-chain', spec: ['component.no-listener'],
		description: 'Functions that components hand on to other components are called only where a component uses them',
		program: [
			['App', def([], [comp('Middle', { onclick: fn(log('passed')), onping: fn(log('ping')) })])],
			['Middle', def(['onclick', 'onping'], [el('a', [], [comp('Ignore', { onclick: prop('onclick') }), comp('Use', { onclick: prop('onclick'), onping: fn(log('wrapped'), call('onping')) })])])],
			['Ignore', def(['onclick'], [el('b', [])])],
			['Use', def(['onclick', 'onping'], [el('c', [on('onclick', prop('onping'))], [show('onclick')])])]
		],
		events: [['a', 'click'], ['b', 'click'], ['c', 'click'], ['c', 'ping']]
	},
	{
		name: 'run-values', spec: ['component.prop'],
		description: 'Texts and functions as on-prefixed attributes of components are the values of the props, whatever the name is',
		program: [
			['App', def([], [comp('Show', { onclick: text('text'), onfoo: fn(log('x')), on: text(''), onClick: text('b') }), comp('Show', { onclick: fn(), onClick: text('c') })])],
			['Show', def(['onclick', 'onfoo', 'on', 'onClick'], [el('a', [], [show('onclick')]), el('b', [], [show('onfoo')]), el('c', [], [show('on')]), el('d', [], [show('onClick')])])]
		],
		events: [['a', 'click']]
	},
	{
		name: 'run-state', spec: ['component.no-listener'],
		description: 'Elements that a component renders after an update do not call an ignored prop either; a handler that the parent wraps around state does its own work',
		program: [
			['App', def([], [comp('Switch', { onclick: fn(log('passed')), onping: fn(log('flip'), toggle(0)) })])],
			['Switch', def(['onclick', 'onping'], [el('a', [on('onping', prop('onping'))], [ifb(0, [el('b', [])], [el('c', [on('onclick', fn(log('own'), toggle(1)))])]), ifb(1, [el('d', [on('onclick', prop('onclick'))])])])])]
		],
		events: [['c', 'click'], ['a', 'ping'], ['b', 'click'], ['d', 'click'], ['b', 'ping'], ['c', 'click']]
	},
	{
		name: 'run-quoted', spec: ['attr.quoted'], quoted: true,
		description: 'Quoted handlers of elements are listeners like unquoted ones, in the capture phase and the bubble phase',
		program: [['App', def([], [el('a', [on('onclick', fn(log('a'))), on('onclickcapture', fn(log('a capture')))], [el('b', [on('onclick', fn(log('b'))), on('onping', fn(log('b ping')))])])])]],
		events: [['b', 'click'], ['b', 'ping'], ['a', 'click']]
	},
	{
		name: 'run-quoted-props', spec: ['attr.quoted', 'component.prop'], quoted: true, noHtml: true,
		description: 'Quoted functions of components are props like unquoted ones, and quoted handlers are the same next to a spread attribute, which can replace them',
		program: [
			['App', def([], [comp('Use', { onclick: fn(log('passed')), onping: fn(log('rest ping')), onfoo: fn(log('rest foo')) })])],
			['Use', def(['onclick'], [el('a', [on('onclick', prop('onclick'))]), el('b', [on('onping', fn(log('own ping'))), { rest: null }, on('onfoo', fn(log('own foo'), call('onclick')))])])]
		],
		events: [['a', 'click'], ['b', 'click'], ['b', 'ping'], ['b', 'foo']]
	},
	{
		name: 'run-other-type', spec: ['component.no-listener'],
		description: 'A prop that a component uses for one type of event on one element is called by no other event, on this element or on others',
		program: [
			['App', def([], [el('o', [on('onfoo', fn(log('outer')))], [comp('Use', { onclick: fn(log('passed click')), onping: fn(log('passed ping')) })])])],
			['Use', def(['onclick', 'onping'], [el('a', [on('onping', prop('onclick'))], [el('b', [on('onfoo', prop('onping'))])]), el('c', [on('onclickcapture', prop('onping'))], [el('d', [])]), el('e', [])])]
		],
		events: [['a', 'click'], ['b', 'click'], ['b', 'ping'], ['a', 'foo'], ['b', 'foo'], ['d', 'click'], ['d', 'ping'], ['e', 'click'], ['e', 'ping'], ['o', 'click']]
	},
	{
		name: 'run-other-case', spec: ['attr.case-sensitive'], noHtml: true,
		description: 'Attributes whose names start with On, ON or oN add no listener',
		program: [['App', def([], [el('a', [on('Onping', fn(log('On')))], [el('b', [on('ONping', fn(log('ON')))], [el('c', [on('oNping', fn(log('oN')))], [el('d', [on('onping', fn(log('on')))])])])])])]],
		events: [['d', 'ping'], ['c', 'ping'], ['a', 'Onping'], ['d', 'ONping']]
	}
];

/** The source text of a function or of the value of a prop. @param {any} s @returns {string} */
function js(s) {
	if (s.text) return JSON.stringify(s.text.s);
	if (s.prop) return s.prop.p;
	const acts = s.fn.acts.map((/** @type {any} */ a) =>
		a.log ? `console.log(${JSON.stringify(a.log.l)});`
		: a.call ? `if (typeof ${a.call.p} === 'function') ${a.call.p}();`
		: a.pass ? `callIt(${a.pass.p});`
		: `flags.g${a.toggle.g} = !flags.g${a.toggle.g};`);
	return `() => {${acts.length ? ` ${acts.join(' ')} ` : ''}}`;
}
/** @param {string} name @param {any} s @param {boolean} [quoted] */
const attribute = (name, s, quoted) =>
	s.text ? `${name}="${s.text.s}"` : s.prop?.p === name && !quoted ? `{${name}}` : quoted ? `${name}='{${js(s)}}'` : `${name}={${js(s)}}`;
/** @param {any} n @param {string} pad @param {boolean} [quoted] @returns {string} */
function template(n, pad, quoted) {
	const inner = (/** @type {any[]} */ ns) => ns.map((k) => template(k, `${pad}\t`, quoted)).join('');
	if (n.show) return `${pad}{typeof ${n.show.p} === 'function' ? 'function' : String(${n.show.p})}\n`;
	if (n.ifb) return `${pad}{#if flags.g${n.ifb.g}}\n${inner(n.ifb.yes)}${n.ifb.no.length ? `${pad}{:else}\n${inner(n.ifb.no)}` : ''}${pad}{/if}\n`;
	if (n.comp) return `${pad}<${[n.comp.name, ...n.comp.props.map((/** @type {[string, any]} */ [k, s]) => attribute(k, s, quoted))].join(' ')} />\n`;
	const attrs = n.el.attrs.map((/** @type {any} */ a) => (a.attr ? attribute(a.attr.name, a.attr.src, quoted) : '{...rest}'));
	return `${pad}<${['div', `id="${n.el.id}"`, ...attrs].join(' ')}>${n.el.kids.length ? `\n${inner(n.el.kids)}${pad}` : ''}</div>\n`;
}
/** @param {any[]} nodes @returns {string} */
const html = (nodes) => nodes.map((n) => ('text' in n ? n.text : `<div id="${n.id}">${html(n.kids)}</div>`)).join('');
/** @param {Run} r @param {string} name @param {any} d */
function component(r, name, d) {
	const body = d.body.map((/** @type {any} */ n) => template(n, '', r.quoted)).join('');
	const lines = [
		...r.program.filter(([n]) => n !== name && new RegExp(`<${n}\\b`).test(body)).map(([n]) => `import ${n} from './${n}.svelte';`),
		...(/callIt|flags/.test(body) ? [`import { ${['callIt', 'flags'].filter((x) => body.includes(x)).join(', ')} } from './lib.svelte.js';`] : [])
	];
	const props = [...d.declared, ...(body.includes('{...rest}') ? ['...rest'] : [])];
	if (props.length) lines.push(`let { ${props.join(', ')} } = $props();`);
	return `${lines.length ? `<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n\n` : ''}${body}`;
}
const LIB = `/** Code outside of the components that calls what it gets. */
export function callIt(value) {
	value();
}

export const flags = $state({ g0: false, g1: false });
`;

for (const r of runs) {
	const out = model('component-events', { program: r.program, root: 'App', events: r.events });
	if (out.error) throw new Error(`${r.name}: ${out.error}`);
	let lib = false;
	for (const [name, d] of r.program) {
		const s = component(r, name, d);
		lib ||= s.includes('lib.svelte.js');
		files.set(`${r.name}/${name === 'App' ? 'main' : name}.svelte`, s);
	}
	if (lib) files.set(`${r.name}/lib.svelte.js`, LIB);
	const quote = (/** @type {string} */ s) => `'${s}'`;
	const steps = r.events.map(([id, type], k) => {
		const { calls, nodes } = out.steps[k];
		return `\t\tfire('${id}', '${type}', [${calls.map(quote).join(', ')}]${r.noHtml ? '' : `, ${quote(html(nodes))}`});\n`;
	});
	count(`runtime`);
	files.set(
		`${r.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of components with callback props\n` +
			`// (formal/lean/SvelteRender/Pkg12Events06.lean, Annex D, \`component-events\`). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(r.spec.map((s) => `event.${s}`))},\n` +
			`\tdescription: ${JSON.stringify(`${r.description} (generated from the Lean model)`)},\n` +
			`\tkind: 'runtime',\n${/toggle/.test(JSON.stringify(r.program)) ? `\tmodes: ['client'], // the flags are state of a module, which the modes share\n` : ''}` +
			`\tcompileOptions: { runes: true },\n${r.noHtml ? '' : `\thtml: ${quote(html(out.nodes))},\n`}\n` +
			`\ttest({ assert, target, logs, window, flushSync }) {\n` +
			`\t\t/** Dispatches a bubbling event and checks the called functions${r.noHtml ? '' : ' and the document after it'}. */\n` +
			`\t\tconst fire = (/** @type {string} */ id, /** @type {string} */ type, /** @type {string[]} */ calls${r.noHtml ? '' : ', /** @type {string} */ html'}) => {\n` +
			`\t\t\ttarget.querySelector(\`#\${id}\`).dispatchEvent(new window.Event(type, { bubbles: true }));\n\t\t\tflushSync();\n` +
			`\t\t\tassert.deepEqual(logs.splice(0), calls, \`\${type} on \${id}\`);\n${r.noHtml ? '' : `\t\t\tassert.htmlEqual(target.innerHTML, html);\n`}\t\t};\n` +
			`${steps.join('')}\t}\n});\n`
	);
}

// ---- the files ---------------------------------------------------------------------------------
const names = [...cases, ...runs].map((c) => c.name);
if (new Set(names).size !== names.length) throw new Error('two cases have the same name');
if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`90-formal-pkg-${KEY}: ${names.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, content);
	}
	console.log(JSON.stringify({ tests: names.length, ...stats }, null, 1));
}
