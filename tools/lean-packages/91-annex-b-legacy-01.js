#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-91-annex-b-legacy-01) for the `on:` and
 * `let:` directives (sec-on-directive, sec-let-directive) from the Lean model of the static
 * semantics (formal/lean/SvelteStatic, `svelte-model check-lets`, the function `checkLets` of
 * Pkg91AnnexBLegacy01Scope.lean: `check` with the scopes of sec-let-directive-scoping) and from `svelte-model let-slots` (`runLets`):
 *
 * - on-syntax-*, let-syntax-*: every form of the production on every element that accepts the
 *   directive (legacy.on.syntax, legacy.let.syntax);
 * - on-name-*, let-name-*: directives with an empty name (legacy.on.early.missing-name,
 *   legacy.let.early.missing-name);
 * - on-value-*, let-value-*: forms of values (legacy.on.early.value, legacy.let.early.value);
 * - modifier-*, passive-*, component-modifier-*: modifiers (legacy.on.early.modifier,
 *   legacy.on.early.passive, legacy.on.early.component-modifier);
 * - deprecated-*: the warning event_directive_deprecated (legacy.on.deprecated);
 * - placement-*: `let:` on every kind of element (legacy.let.early.placement);
 * - constant-*: assignments and `bind:` of the bindings of `let:` (legacy.let.constant), in the
 *   content, in the start tag and in named slots (sec-let-directive-scoping);
 * - svelte-component-*: every kind of directive on `svelte:component`
 *   (legacy.svelte-component.early.directive);
 * - slots-*: programs that render slot content with `let:` directives, in runes mode and in
 *   legacy mode (legacy.let.runes-mode).
 *
 * The component of the input is the abstract syntax that the model constructs from its own parse of
 * the source text (`svelte-model ast`); the answers of the JavaScript oracles come from
 * tools/lean-check/convert.js. The abstract syntax of convert.js, when the reference parses the
 * source text, must give the same codes, otherwise the script fails. The script also checks the hypotheses `DistinctItems` and
 * `NoOptionsItemAt` of the theorems on every test.
 *
 * Not generated: an unquoted value of two or more expression tags without text (`on:x={a}{b}`),
 * which the requirement on values does not decide and the reference rejects, and patterns with
 * default values, rest elements or arrays, which the reference gets wrong
 * (sec-annex-f-let-destructure). `let:` on `svelte:element` is left out because the reference
 * crashes (sec-annex-f-let-svelte-element; `91-legacy/let-svelte-element-named-slot` tests it).
 *
 *   node tools/lean-packages/91-annex-b-legacy-01.js [--check]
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

const KEY = '91-annex-b-legacy-01';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

/** @typedef {{ name: string, template: string, options: any, spec: string[], description: string, props?: Record<string, any> }} Case */
/** @type {Case[]} */
const cases = [];

const MODES = /** @type {const} */ ([
	['runes', { runes: true }, 'in runes mode'],
	['legacy', { runes: false }, 'in legacy mode']
]);

/** Adds a case in both modes. @param {string} name @param {string} template @param {string[]} spec @param {string} description */
function both(name, template, spec, description) {
	for (const [mode, options, where] of MODES) cases.push({ name: `${name}-${mode}`, template, options, spec, description: `${description} ${where}` });
}

/** The elements: key, words, source text with an item in the start tag.
 * @type {Record<string, [string, (item: string) => string]>} */
const EL = {
	element: ['a regular element', (i) => `<p ${i}>a</p>`],
	void: ['a void element', (i) => `<input ${i}>`],
	'svelte-element': ['svelte:element', (i) => `<svelte:element this={'p'} ${i} />`],
	window: ['svelte:window', (i) => `<svelte:window ${i} />`],
	document: ['svelte:document', (i) => `<svelte:document ${i} />`],
	body: ['svelte:body', (i) => `<svelte:body ${i} />`],
	component: ['a component', (i) => `<Child ${i} />`],
	'svelte-component': ['svelte:component', (i) => `<svelte:component this={Child} ${i} />`],
	'svelte-self': ['svelte:self', (i) => `{#if c}<svelte:self ${i} />{/if}`],
	slot: ['a slot element', (i) => `<slot ${i} />`],
	fragment: ['svelte:fragment', (i) => `<Child><svelte:fragment slot="s" ${i}>a</svelte:fragment></Child>`]
};
const ON = ['element', 'void', 'svelte-element', 'window', 'document', 'body', 'component', 'svelte-component', 'svelte-self'];
const LET = ['element', 'component', 'svelte-component', 'svelte-self', 'slot', 'fragment'];

// ---- legacy.on.syntax, legacy.let.syntax --------------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const on = [
		['forward', 'on:foo', 'on:foo without a handler'],
		['handler', 'on:foo={f}', 'on:foo with a handler'],
		['arrow', 'on:foo={(e) => f(e)}', 'on:foo with an arrow function'],
		['quoted', 'on:foo="{f}"', 'on:foo with a handler in double quotes'],
		['once', 'on:foo|once={f}', 'on:foo|once with a handler'],
		['spaces', 'on:foo = { f }', 'on:foo with white space around = and inside the braces']
	];
	for (const el of ON) for (const [key, item, what] of on) both(`on-syntax-${el}-${key}`, EL[el][1](item), ['legacy.on.syntax'], `${what} on ${EL[el][0]}`);
	/** @type {Array<[string, string, string]>} */
	const more = [
		['single', "on:foo='{f}'", 'on:foo with a handler in single quotes'],
		['quoted-spaces', 'on:foo="{ f }"', 'on:foo with white space inside the braces in quotes'],
		['newline', 'on:foo\n\t=\n\t{f}', 'on:foo with line terminators around ='],
		['colon', 'on:foo:bar={f}', 'on:foo:bar, an event type with a colon'],
		['dash', 'on:foo-bar={f}', 'on:foo-bar'],
		['dollar', 'on:$foo={f}', 'on:$foo'],
		['between', 'title="t" on:foo={f} lang="en"', 'on:foo between two attributes'],
		['two', 'on:foo={f} on:foo={f}', 'two on:foo directives']
	];
	for (const [key, item, what] of more) both(`on-syntax-element-${key}`, EL.element[1](item), ['legacy.on.syntax'], `${what} on ${EL.element[0]}`);
	/** @type {Array<[string, string, string]>} */
	const lets = [
		['plain', 'let:x', 'let:x'],
		['rename', 'let:x={y}', 'let:x={y}'],
		['object', 'let:x={{ y, z: w }}', 'let:x with an object pattern'],
		['quoted', 'let:x="{y}"', 'let:x with a value in double quotes'],
		['spaces', 'let:x = { y }', 'let:x with white space around = and inside the braces'],
		['two', 'let:x let:y', 'two let: directives']
	];
	for (const el of LET) for (const [key, item, what] of lets) both(`let-syntax-${el}-${key}`, EL[el][1](item), ['legacy.let.syntax'], `${what} on ${EL[el][0]}`);
}

// ---- the names ----------------------------------------------------------------------------------
{
	const forms = [['none', ''], ['value', '={f}'], ['modifier', '|once'], ['modifier-value', '|once={f}'], ['quoted', '="{f}"']];
	for (const el of ON) for (const [key, rest] of forms) both(`on-name-${el}-${key}`, EL[el][1](`on:${rest}`), ['legacy.on.early.missing-name'], `on:${rest}, without an event type, on ${EL[el][0]}`);
	for (const el of LET) for (const [key, rest] of forms) both(`let-name-${el}-${key}`, EL[el][1](`let:${rest}`), ['legacy.let.early.missing-name'], `let:${rest}, without a slot prop name, on ${EL[el][0]}`);
	both('on-name-second', EL.element[1]('on:foo={f} on:={f}'), ['legacy.on.early.missing-name'], 'on: without an event type after another on: directive');
	both('let-name-second', EL.component[1]('let:x let:'), ['legacy.let.early.missing-name'], 'let: without a slot prop name after another let: directive');
}

// ---- the values ---------------------------------------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const values = [
		['text', 'a', 'an unquoted text'],
		['text-quoted', '"a"', 'a quoted text'],
		['empty', '""', 'an empty quoted value'],
		['empty-single', "''", 'an empty value in single quotes'],
		['before', 'a{f}', 'a text before an expression'],
		['after', '{f}a', 'a text after an expression'],
		['quoted-space', '"{f} "', 'a space after the expression in quotes'],
		['quoted-two', '"{f}{f}"', 'two expressions in quotes'],
		['modifier', '{f}|once', 'a modifier after the value'],
		['expression', '{f}', 'one expression'],
		['quoted', '"{f}"', 'one expression in quotes']
	];
	for (const el of ['element', 'window', 'component'])
		for (const [key, v, what] of values) both(`on-value-${el}-${key}`, EL[el][1](`on:foo=${v}`), ['legacy.on.early.value'], `on:foo with ${what} on ${EL[el][0]}`);
	for (const el of ['element', 'component', 'slot'])
		for (const [key, v, what] of values) both(`let-value-${el}-${key}`, EL[el][1](`let:x=${v.replaceAll('f', 'y')}`), ['legacy.let.early.value'], `let:x with ${what} on ${EL[el][0]}`);
}

// ---- the modifiers ------------------------------------------------------------------------------
{
	const known = ['preventDefault', 'stopPropagation', 'stopImmediatePropagation', 'capture', 'once', 'passive', 'nonpassive', 'self', 'trusted'];
	const unknown = ['foo', 'Once', 'preventdefault', 'local', ''];
	const MOD = 'legacy.on.early.modifier';
	for (const el of ['element', 'svelte-element']) {
		for (const m of known) both(`modifier-${el}-${m.toLowerCase()}`, EL[el][1](`on:foo|${m}={f}`), [MOD], `on:foo|${m} on ${EL[el][0]}`);
		unknown.forEach((m, k) => both(`modifier-${el}-unknown-${k}`, EL[el][1](`on:foo|${m}={f}`), [MOD], `on:foo|${m} on ${EL[el][0]}`));
	}
	both('modifier-element-many', EL.element[1](`on:foo|${known.filter((m) => m !== 'passive').join('|')}={f}`), [MOD], 'on:foo with every modifier but passive on a regular element');
	both('modifier-element-last', EL.element[1]('on:foo|once|foo'), [MOD], 'on:foo|once|foo without a handler on a regular element');
	for (const el of ['window', 'document', 'body'])
		for (const [key, m] of [['unknown', 'foo'], ['passive', 'passive|preventDefault'], ['self', 'self']])
			both(`modifier-${el}-${key}`, EL[el][1](`on:foo|${m}={f}`), [MOD], `on:foo|${m} on ${EL[el][0]}, where modifiers are not validated`);

	const lists = ['passive|preventDefault', 'preventDefault|passive', 'passive|nonpassive', 'nonpassive|passive', 'passive|once|preventDefault', 'passive', 'nonpassive|preventDefault', 'passive|once', 'passive|passive'];
	for (const el of ['element', 'svelte-element'])
		lists.forEach((m, k) => both(`passive-${el}-${k}`, EL[el][1](`on:foo|${m}={f}`), ['legacy.on.early.passive'], `on:foo|${m} on ${EL[el][0]}`));

	for (const el of ['component', 'svelte-component', 'svelte-self'])
		for (const [key, m] of [['none', ''], ['once', '|once'], ['capture', '|capture'], ['unknown', '|foo'], ['once-once', '|once|once'], ['once-self', '|once|self'], ['passive', '|passive|nonpassive']])
			both(`component-modifier-${el}-${key}`, EL[el][1](`on:foo${m}={f}`), ['legacy.on.early.component-modifier'], `on:foo${m} on ${EL[el][0]}`);
}

// ---- legacy.on.deprecated -----------------------------------------------------------------------
{
	const D = ['legacy.on.deprecated'];
	for (const el of ON) both(`deprecated-${el}`, EL[el][1]('on:foo={f}'), D, `The warning for on:foo on ${EL[el][0]}`);
	both('deprecated-each', '<p on:foo={f} on:bar={f}>a</p>\n<div><span on:baz>a</span></div>\n<Child on:foo />', D, 'The warning for each on: directive of regular elements, not for that of a component,');
	both('deprecated-blocks', '{#if c}<p on:foo>a</p>{:else}<p on:bar>a</p>{/if}\n{#each [c] as d}<svelte:element this={d} on:foo />{/each}\n<Child><p on:foo>a</p></Child>', D, 'The warning for on: directives in blocks and in a component');
	both('deprecated-ignored', '<!-- svelte-ignore event_directive_deprecated -->\n<p on:foo={f}>a</p>\n<p on:bar={f}>a</p>', D, 'The warning is suppressed for one of two elements');
}

// ---- legacy.let.early.placement -----------------------------------------------------------------
{
	const P = ['legacy.let.early.placement'];
	const own = {
		head: ['svelte:head', (/** @type {string} */ i) => `<svelte:head ${i}></svelte:head>`],
		title: ['a title element of svelte:head', (/** @type {string} */ i) => `<svelte:head><title ${i}>a</title></svelte:head>`],
		boundary: ['svelte:boundary', (/** @type {string} */ i) => `<svelte:boundary ${i}>a</svelte:boundary>`],
		options: ['svelte:options', (/** @type {string} */ i) => `<svelte:options ${i} />`]
	};
	for (const [el, [what, write]] of Object.entries({ ...EL, ...own }).filter(([el]) => el !== 'svelte-element'))
		for (const [key, item] of [['plain', 'let:x'], ['value', 'let:x={y}']])
			both(`placement-${el}-${key}`, /** @type {any} */ (write)(item), P, `${item} on ${what}`);
	both('placement-element-slot', '<Child><p slot="s" let:x>{x}</p></Child>', P, 'let:x on a regular element with a slot attribute');
}

// ---- legacy.let.constant ------------------------------------------------------------------------
{
	const C = ['legacy.let.constant'];
	/** @type {Array<[string, string, string]>} */
	const templates = [
		['assign', '<Child let:x><button onclick={() => (x = 1)}>{x}</button></Child>', 'An assignment to the binding of let:x'],
		['update', '<Child let:x><button onclick={() => x++}>{x}</button></Child>', 'An update of the binding of let:x'],
		['compound', '<Child let:x><button onclick={() => (x += 1)}>{x}</button></Child>', 'A compound assignment to the binding of let:x'],
		['rename', '<Child let:x={y}><button onclick={() => (y = 1)}>{y}</button></Child>', 'An assignment to the binding of let:x={y}'],
		['object', '<Child let:x={{ y, z: w }}><button onclick={() => (w = 1)}>{y}{w}</button></Child>', 'An assignment to a binding of an object pattern'],
		['pattern', '<Child let:x><button onclick={() => ([x] = [1])}>{x}</button></Child>', 'A destructuring assignment to the binding of let:x'],
		['nested', '<Child let:x>{#if c}<p>{#each [c] as d}<button onclick={() => (x = d)}>{x}</button>{/each}</p>{/if}</Child>', 'An assignment inside blocks of the content'],
		['element', '<Child><p slot="s" let:x><button onclick={() => (x = 1)}>{x}</button></p></Child>', 'An assignment in the content of an element with a slot attribute'],
		['bind', '<Child let:x><input bind:value={x}></Child>', 'bind:value of the binding of let:x'],
		['bind-shorthand', '<Child let:value><input bind:value></Child>', 'bind:value without a value, of the binding of let:value'],
		['bind-rename', '<Child let:x={y}><input bind:value={y}></Child>', 'bind:value of the binding of let:x={y}'],
		['bind-this', '<Child let:x><p bind:this={x}>a</p></Child>', 'bind:this of the binding of let:x'],
		['bind-component', '<Child let:x><Child bind:v={x} /></Child>', 'bind: on a component of the binding of let:x'],
		['bind-nested', '<Child let:x>{#if c}<p><input bind:value={x}></p>{/if}</Child>', 'bind:value of the binding of let:x inside a block'],
		['shadowed', '<Child let:x><button onclick={(x) => (x = 1)}>{x}</button></Child>', 'An assignment to a parameter that shadows the binding of let:x'],
		['member', '<Child let:x><button onclick={() => (x.y = 1)}>{x}</button></Child>', 'An assignment to a property of the value of let:x'],
		['bind-member', '<Child let:x><input bind:value={x.y}></Child>', 'bind:value of a property of the value of let:x'],
		// the start tag of an element with a slot attribute
		['tag', '<Child><button slot="s" let:x onclick={() => (x = 1)}>a</button></Child>', 'An assignment in the start tag with let:x, on an element with a slot attribute'],
		['tag-order', '<Child><button slot="s" onclick={() => x++} let:x>a</button></Child>', 'An update in the start tag before let:x'],
		['tag-shadows', '<Child><button slot="s" let:v onclick={() => (v = 1)}>a</button></Child>', 'An assignment in the start tag to the binding of let:v, which shadows a variable of the script'],
		['tag-directive', '<Child><p slot="s" let:x={{ y }} use:act={() => (y = 1)}>a</p></Child>', 'An assignment in the value of a directive next to an object pattern'],
		['tag-bind', '<Child><input slot="s" let:x bind:value={x}></Child>', 'bind:value in the start tag with let:x'],
		['tag-bind-shorthand', '<Child><input slot="s" let:value bind:value></Child>', 'bind:value without a value in the start tag with let:value'],
		['tag-component', '<Child><Child slot="s" let:x v={() => (x = 1)} /></Child>', 'An assignment in an attribute of a component with a slot attribute and let:x'],
		['tag-component-on', '<Child><Child slot="s" let:x on:foo={() => (x = 1)} /></Child>', 'An assignment in an on: handler of a component with a slot attribute and let:x'],
		['tag-component-bind', '<Child><Child slot="s" let:x bind:v={x} /></Child>', 'bind: on a component with a slot attribute and let:x'],
		['tag-svelte-component', '<Child><svelte:component this={Child} slot="s" let:x v={() => (x = 1)} /></Child>', 'An assignment in an attribute of svelte:component with a slot attribute and let:x'],
		['tag-svelte-self', '<Child><svelte:self slot="s" let:x v={() => (x = 1)} /></Child>', 'An assignment in an attribute of svelte:self with a slot attribute and let:x'],
		// the start tag of a component without a slot attribute is outside of the scope
		['tag-default', '<Child let:v v={() => (v = 1)}>{v}</Child>', 'An assignment to a variable of the script in the start tag of a component with let:v'],
		['tag-default-bind', '<Child let:c bind:v={c} />', 'bind: of a variable of the script in the start tag of a component with let:c'],
		['tag-default-unresolved', '<Child let:x bind:v={x} />', 'bind: in the start tag of a component does not see the binding of let:x'],
		// the bindings of a component are not visible in its named slots
		['named-slot', '<Child let:v><button slot="s" onclick={() => (v = 1)}>a</button></Child>', 'An assignment to a variable of the script in the start tag of an element for a named slot'],
		['named-slot-content', '<Child let:v><p slot="s">{#if c}<button onclick={() => (v = 1)}>a</button>{/if}</p></Child>', 'An assignment to a variable of the script in the content of an element for a named slot'],
		['named-slot-fragment', '<Child let:v><svelte:fragment slot="s"><button onclick={() => (v = 1)}>a</button></svelte:fragment></Child>', 'An assignment to a variable of the script in svelte:fragment for a named slot'],
		['named-slot-unresolved', '<Child let:x><p slot="s"><input bind:value={x}></p></Child>', 'bind:value in a named slot does not see the binding of let:x of the component'],
		['named-slot-own', '<Child let:v><p slot="s" let:v><button onclick={() => (v = 1)}>{v}</button></p></Child>', 'An assignment in a named slot to the binding of its own let:v'],
		['fragment', '<Child><svelte:fragment slot="s" let:x><button onclick={() => (x = 1)}>{x}</button></svelte:fragment></Child>', 'An assignment in the content of svelte:fragment with let:x'],
		['slotted-named', '<Child><Child slot="s" let:x><p slot="s"><button onclick={() => (x = 1)}>{x}</button></p></Child></Child>', 'An assignment in a named slot of a component that has itself a slot attribute and let:x'],
		['outside', '<Child let:x>{x}</Child><button onclick={() => (v = 1)}>a</button>', 'An assignment outside the content to a variable of the script']
	];
	for (const [key, t, what] of templates) both(`constant-${key}`, t, C, what);
	// legacy mode only: the model does not give the warning non_reactive_update of runes mode, whose rule
	// resolves the names in named slots as `check` does
	cases.push({ name: 'constant-named-slot-bind-legacy', template: '<Child let:v><input slot="s" bind:value={v}></Child>', options: { runes: false }, spec: C, description: 'bind:value of a variable of the script on an element for a named slot in legacy mode' });
}

// ---- legacy.svelte-component.early.directive ----------------------------------------------------
{
	/** @type {Array<[string, string]>} */
	const items = [['class', 'class:active'], ['class-value', 'class:active={c}'], ['style', 'style:color="red"'], ['use', 'use:act'], ['use-value', 'use:act={c}'], ['transition', 'transition:trans'], ['in', 'in:trans'], ['out', 'out:trans'], ['animate', 'animate:trans'], ['bind', 'bind:v={v}'], ['bind-this', 'bind:this={v}'], ['on', 'on:foo={f}'], ['let', 'let:x']];
	for (const el of ['svelte-component', 'component'])
		for (const [key, item] of items) both(`svelte-component-${el === 'component' ? 'same-' : ''}${key}`, EL[el][1](item), ['legacy.svelte-component.early.directive'], `${item} on ${EL[el][0]}`);
}

// ---- legacy.let.runes-mode ----------------------------------------------------------------------
{
	const R = ['legacy.let.runes-mode'];
	/** @type {Array<[string, string, Record<string, any>, string]>} */
	const programs = [
		['plain', '<Child let:x>{x}</Child>', { x: 'ok' }, 'let:x'],
		['two', '<Child let:x let:y>{x}-{y}</Child>', { x: 1, y: 2 }, 'let:x and let:y'],
		['swap', '<Child let:x={y} let:y={x}>{x}-{y}</Child>', { x: 1, y: 2 }, 'let:x={y} and let:y={x}'],
		['rename', '<Child let:x={other}>{other}{other}</Child>', { x: 'a' }, 'let:x={other}'],
		['object', '<Child let:p={{ a, b: c }}>{a}-{c}</Child>', { p: { a: 1, b: 2 } }, 'an object pattern'],
		['nested', '<Child let:p={{ a: { b: { c } }, d }}>{c}-{d}</Child>', { p: { a: { b: { c: 'x' } }, d: 'y' } }, 'a nested object pattern'],
		['missing', '<Child let:x let:z>{x}[{z}]</Child>', { x: 'a' }, 'a slot prop that the slot does not pass'],
		['missing-property', '<Child let:p={{ a, z }}>{a}[{z}]</Child>', { p: { a: 1 } }, 'a property that the slot prop does not have'],
		['quoted', '<Child let:x="{y}">{y}</Child>', { x: 'q' }, 'a quoted value'],
		['string-key', "<Child let:p={{ 'a-b': c }}>{c}</Child>", { p: { 'a-b': 'k' } }, 'an object pattern with a string key'],
		['svelte-component', '<svelte:component this={Child} let:x>{x}</svelte:component>', { x: 's' }, 'let:x on svelte:component']
	];
	for (const [key, t, props, what] of programs)
		for (const [mode, options, where] of MODES)
			cases.push({ name: `slots-${key}-${mode}`, template: t, options, spec: mode === 'runes' ? R : ['legacy.let.syntax'], description: `A program with ${what} renders the slot props ${where}`, props });
}

/** @param {Case} c */
function source(c) {
	if (c.props) return `<script>\n\timport Child from './Child.svelte';\n</script>\n\n${c.template}\n`;
	return `<script>
	import Child from './Child.svelte';
	let c = 'p';
	let v;
	function f() {}
	function act() {}
	function trans() {
		return {};
	}
</script>

${c.template}
`;
}

/** A slot prop as JavaScript source. @param {any} v @returns {string} */
const literal = (v) => (typeof v === 'object' ? `{ ${Object.entries(v).map(([k, x]) => `${/^\w+$/.test(k) ? k : `'${k}'`}: ${literal(x)}`).join(', ')} }` : typeof v === 'string' ? `'${v}'` : String(v));
/** A slot prop as input of `let-slots` (`SlotVal`). @param {any} v @returns {any} */
const slotVal = (v) => (typeof v === 'object' ? { object: { fields: Object.entries(v).map(([k, x]) => [k, slotVal(x)]) } } : { prim: { text: String(v) } });

/** @param {Case} c */
const child = (c) => (c.props ? `<svelte:options runes={false} />\n\n<slot ${Object.entries(c.props).map(([k, v]) => `${k}={${literal(v)}}`).join(' ')} />\n` : `<script>\n\texport let v = undefined;\n</script>\n\n<p>{v}</p>\n<slot />\n<slot name="s" />\n`);

// ---- the model ---------------------------------------------------------------------------------
/** The reference rejects a directive without a name or with text in its value while it parses. For
 * such a case, the oracle answers come from the source text with `-` for the `:` of the directives
 * (attributes with the same expressions at the same positions), and with an element for
 * `<svelte:options>`, whose directives the reference rejects then too. */
const standIn = cases.map((c) => /\b(on|let):([=|\s/>]|$)/.test(c.template) || /^(on|let)-value-/.test(c.name) || c.template.includes('<svelte:options'));
const inputs = cases.map((c, k) => convert(standIn[k] ? source(c).replace(/\b(on|let):(?=[^ ]*)/g, '$1-').replace('<svelte:options', '<svelte-options') : source(c), c.options));
const parsed = await runAst(
	cases.map((c, k) => astItem(source(c), { fragments: inputs[k].syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);
/** @param {string} command @param {any[]} xs */
const run = (command, xs) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));
const ready = parsed.map((p, k) => {
	if (!p.ok) throw new Error(`${cases[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
	return { ...inputs[k], component: p.component };
});
const outs = run('check-lets', ready);
const other = run('check-lets', inputs.map((x, k) => (standIn[k] ? ready[k] : x)));
const slotCases = cases.map((c, k) => k).filter((k) => cases[k].props);
const slots = new Map(run('let-slots', slotCases.map((k) => ({ ...ready[k], props: slotVal(cases[k].props) }))).map((/** @type {any} */ r, /** @type {number} */ j) => [slotCases[j], r]));

/** The spans of the items of all start tags in a tree. @param {any} x @param {string[]} out */
function itemSpans(x, out = []) {
	if (Array.isArray(x)) for (const y of x) itemSpans(y, out);
	else if (x && typeof x === 'object') {
		if (Array.isArray(x.attributes))
			for (const i of x.attributes) {
				const [v] = Object.values(i);
				const { span } = v.span ? v : (v.a ?? v.d);
				out.push(`${span.start}-${span.stop}`);
			}
		for (const y of Object.values(x)) itemSpans(y, out);
	}
	return out;
}
// the hypotheses `DistinctItems` and `NoOptionsItemAt` of the theorems
parsed.forEach((p, k) => {
	const spans = [...itemSpans(p.component.fragment), ...itemSpans(p.component.options)];
	if (!spans.length) throw new Error(`${cases[k].name}: no item of a start tag found`);
	if (new Set(spans).size !== spans.length) throw new Error(`${cases[k].name}: two items have the same span`);
});

/** @param {any} r @param {string} severity @returns {string[]} */
const codes = (r, severity) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === severity).map((/** @type {any} */ d) => d.code);

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error || other[k].error) throw new Error(`${c.name}: ${r.error ?? other[k].error}`);
	const errors = [...new Set(codes(r, 'error'))];
	if (errors.join() !== [...new Set(codes(other[k], 'error'))].join() || r.mode !== other[k].mode)
		throw new Error(`${c.name}: the abstract syntax of convert.js gives ${JSON.stringify(other[k])}, that of the model ${JSON.stringify(r)}`);
	// the specification does not order early errors
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const warnings = codes(r, 'warning').sort();
	const outcome = errors[0] ?? (warnings.length ? `compile with ${[...new Set(warnings)].join(', ')}` : 'compile');
	stats[outcome] = (stats[outcome] ?? 0) + 1;
	const options = `\tcompileOptions: ${JSON.stringify(c.options)},\n`;
	let result;
	if (c.props) {
		const s = slots.get(k);
		if (typeof s.text !== 'string') throw new Error(`${c.name}: ${JSON.stringify(s)}`);
		result = `\tkind: 'runtime',\n${options}\twarnings: ${JSON.stringify(s.warnings)},\n\thtml: ${JSON.stringify(s.text)}\n`;
	} else if (errors.length) result = `\tkind: 'compile-error',\n${options}\terror: { code: '${errors[0]}' }\n`;
	else result = `\tkind: 'compile',\n${options}\twarnings: ${JSON.stringify(warnings)}\n`;
	files.set(`${c.name}/main.svelte`, source(c));
	files.set(`${c.name}/Child.svelte`, child(c));
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic, Annex D, \`${c.props ? 'let-slots' : 'check-lets'}\`; mode ${r.mode}). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n${result}});\n`
	);
});

// ---- the files ---------------------------------------------------------------------------------
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');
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
	console.log(`90-formal-pkg-${KEY}: ${files.size / 3} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: files.size / 3, ...stats }, null, 1));
}
