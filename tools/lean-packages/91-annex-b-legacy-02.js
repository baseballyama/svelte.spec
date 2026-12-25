#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-91-annex-b-legacy-02) for the early errors and
 * deprecation warnings of slot elements, `slot` attributes, `svelte:fragment`, `svelte:component` and
 * `svelte:self` (sec-slot-element, sec-slot-attribute, sec-legacy-svelte-fragment,
 * sec-legacy-svelte-component, sec-legacy-svelte-self) from the Lean model of the static semantics
 * (formal/lean/SvelteStatic, `svelte-model check-slots`, the function `checkSlots` of
 * Pkg91AnnexBLegacy02Slots.lean: `check` with `slot_default_duplicate` and
 * `slot_attribute_invalid_placement` as the requirements define them).
 *
 * An invalid form has a test of its own, because a test checks one error code. The valid forms of a
 * requirement are together in one test.
 *
 * The component of the input is the abstract syntax that the model constructs from its own parse of
 * the source text (`svelte-model ast`); the answers of the JavaScript oracles come from
 * tools/lean-check/convert.js. The abstract syntax of convert.js, when the reference parses the source
 * text, must give the same result, otherwise the script fails. The script also checks the hypothesis
 * `DistinctElements` of the theorems on every test, and `ClassNamesApart` holds because no test has a
 * class.
 *
 * Not generated, because the reference disagrees with the specification: `svelte:self` whose only
 * suitable ancestor is `svelte:component`, a component or `svelte:element` with `slot="default"` that no
 * other child accompanies, a render tag next to a reference `$$slots` to a parameter with that name, and
 * a `svelte-ignore` comment before a sibling of an element in the content of a component.
 *
 *   node tools/lean-packages/91-annex-b-legacy-02.js [--check]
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

const KEY = '91-annex-b-legacy-02';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

/** @typedef {{ name: string, template: string, options: any, spec: string[], description: string, script: string, module: string }} Case */
/** @type {Case[]} */
const cases = [];

const RUNES = { runes: true };
const LEGACY = { runes: false };

/** Adds a case, in legacy mode unless `options` says otherwise.
 * @param {string} name @param {string} spec @param {string} template @param {string} description
 * @param {any} [options] @param {string} [script] @param {string} [module] */
const add = (name, spec, template, description, options = LEGACY, script = '', module = '') =>
	cases.push({ name, template, options, spec: [`legacy.${spec}`], description, script, module });

// ---- slot elements ------------------------------------------------------------------------------
{
	const N = 'slot.early.name';
	add('slot-name-no-value', N, '<slot name />', 'A name attribute of a slot element without a value');
	add('slot-name-expression', N, '<slot name={e} />', 'A name attribute of a slot element with an expression', RUNES);
	add('slot-name-shorthand', N, '<slot {name} />', 'A shorthand name attribute of a slot element');
	add('slot-name-quoted-expression', N, '<slot name="{e}" />', 'A name attribute of a slot element with a quoted single expression');
	add('slot-name-mixed', N, '<slot name="a{e}" />', 'A name attribute of a slot element with text and an expression');
	const D = 'slot.early.name-default';
	add('slot-name-default', D, '<slot name="default" />', 'A slot element with the name default');
	add('slot-name-default-reference', D, '<p><slot name=defaul&#116; /></p>', 'A slot element with the name default, unquoted and written with a character reference', RUNES);
	add('slot-name-valid', D, '<slot />\n<slot name="Default" />\n<slot name=" default" />\n<slot name="default2" />\n<slot name="" />\n<slot name=a />', 'Slot elements with other texts than default as their names, and one without a name');

	const A = 'slot.early.attribute';
	for (const [key, item, options] of /** @type {Array<[string, string, any?]>} */ ([
		['on', 'on:click={f}'], ['bind', 'bind:v={v}'], ['bind-this', 'bind:this={v}'], ['class', 'class:a={e}', RUNES], ['style', 'style:color="red"'],
		['use', 'use:f'], ['transition', 'transition:f'], ['in', 'in:f'], ['out', 'out:f', RUNES], ['attachment', '{@attach f}', RUNES]
	])) add(`slot-item-${key}`, A, `<slot ${item} />`, `${item} on a slot element`, options);
	add('slot-item-valid', A, '<slot a="b" {e} {...v} let:x />\n<slot name="s" onclick={f} />', 'Attributes, a spread attribute and a let: directive on slot elements');

	const C = 'slot.early.snippet-conflict';
	const S = '{#snippet s()}a{/snippet}\n';
	add('conflict-slot-runes', C, `${S}{@render s()}\n<slot />`, 'A render tag and a slot element in runes mode', RUNES);
	add('conflict-slot-deep', C, `${S}{#if e}<p>{@render s()}</p>{/if}\n<Child><p slot="s"><slot name="a" /></p></Child>`, 'A render tag in a block and a slot element in slot content');
	add('conflict-slot-in-snippet', C, '{#snippet s()}<slot />{/snippet}\n{@render s()}', 'A slot element in the snippet that is rendered');
	add('conflict-dollar-template', C, `${S}{@render s()}\n{#if $$slots.a}b{/if}`, 'A render tag and a reference to $$slots in the template');
	add('conflict-dollar-script', C, `${S}{@render s()}`, 'A render tag and a reference to $$slots in a function of the script', LEGACY, '\tconst has = () => $$slots.a;\n');
	add('conflict-dollar-module-script', C, `${S}{@render s()}`, 'A render tag and a reference to $$slots in the module script', RUNES, '', '\tconst has = () => $$slots.a;\n');
	add('conflict-dollar-custom-element', C, `${S}{@render s()}\n{$$slots.a}`, 'A render tag and a reference to $$slots in a custom element', { ...LEGACY, customElement: true });
	add('conflict-custom-element-null', C, `<svelte:options customElement={null} />\n${S}{@render s()}\n<slot />`, 'A render tag and a slot element with customElement={null}, which does not make a custom element');
	add('conflict-custom-element', C, `${S}{@render s()}\n<slot />\n<slot name="a" />`, 'A render tag and slot elements in a custom element', { ...LEGACY, customElement: true });
	add('conflict-custom-element-tag', C, `<svelte:options customElement="x-y" />\n${S}{@render s()}\n<slot />`, 'A render tag and a slot element with a customElement attribute', RUNES);
	add('conflict-no-render', C, `${S}<Child>{#snippet b()}a{/snippet}</Child>\n<slot />\n{$$slots.a}`, 'Snippet blocks without a render tag next to a slot element and $$slots');
	add('conflict-shadowroot', C, `${S}{@render s()}\n<div><template shadowrootmode="open"><slot></slot></template></div>`, 'A render tag and a slot element inside a template with shadowrootmode, which is a regular element');

	add('conflict-render-only', C, '{#snippet s($$slots)}{$$slots}{/snippet}\n<Child />', 'A parameter named $$slots and a component element, without a render tag');

	const W = 'slot.deprecated';
	const slots = '<slot />\n{#if e}<p><slot name="a">b</slot></p>{/if}\n<Child><slot name="b" slot="s" /></Child>\n<!-- svelte-ignore slot_element_deprecated -->\n<slot name="c" />\n<div><template shadowrootmode="open"><slot></slot></template></div>';
	add('slot-deprecated-runes', W, slots, 'The warning for each slot element in runes mode, but not for an ignored one and one in a template with shadowrootmode', RUNES);
	add('slot-deprecated-legacy', W, slots, 'No warning for slot elements in legacy mode');
	add('slot-deprecated-custom-element', W, slots, 'No warning for slot elements of a custom element in runes mode', { ...RUNES, customElement: true });
}

// ---- slot attributes ----------------------------------------------------------------------------
{
	const S = 'slot-attr.slot-element';
	add('attr-slot-element', S, '<slot slot="a" />\n<p><slot name="b" slot={e} /></p>\n<Child>\n\t<slot name="c" slot="s" />\n\t<slot name="d" slot="s" />\n\t<slot name="e" slot={e} />\n\t<slot name="f" slot />\n\t<slot name="g" slot="default" />\n\t<slot name="h" slot="default" />\n\t<p slot="s">a</p>\n\t<div><slot name="i" slot="s" /></div>\n</Child>\n<Child>{#snippet t()}<slot name="j" slot={e} />{/snippet}</Child>', 'slot attributes of slot elements at the top level, next to the same value on a sibling, with an expression, without a value and in a snippet block');

	const V = 'slot-attr.early.static';
	add('attr-static-expression', V, '<Child><p slot={e}>a</p></Child>', 'A slot attribute with an expression in a component');
	add('attr-static-no-value', V, '<svelte:component this={Child}><p slot>a</p></svelte:component>', 'A slot attribute without a value in svelte:component');
	add('attr-static-quoted', V, '{#if e}<svelte:self><p slot="{e}">a</p></svelte:self>{/if}', 'A slot attribute with a quoted expression in svelte:self');
	add('attr-static-mixed-component', V, '<Child><Child slot="a{e}" /></Child>', 'A slot attribute with text and an expression on a component', RUNES);
	add('attr-static-svelte-component', V, '<Child><svelte:component this={Child} slot={e} /></Child>', 'A slot attribute with an expression on svelte:component');
	add('attr-static-svelte-self', V, '<Child><svelte:self slot={e} /></Child>', 'A slot attribute with an expression on svelte:self');
	add('attr-static-svelte-element', V, "<Child><svelte:element this={'p'} slot={e} /></Child>", 'A slot attribute with an expression on svelte:element');
	add('attr-static-fragment', V, '<Child><svelte:fragment slot={e}>a</svelte:fragment></Child>', 'A slot attribute with an expression on svelte:fragment');
	add('attr-static-snippet', V, '{#snippet s()}<p slot={e}>a</p>{/snippet}', 'A slot attribute with an expression in a snippet block');

	const P = 'slot-attr.early.placement';
	add('attr-placement-top', P, '<p slot="a">b</p>', 'A slot attribute on a regular element at the top level', RUNES);
	add('attr-placement-element', P, '<div><p slot="a">b</p></div>', 'A slot attribute on a regular element in a regular element');
	add('attr-placement-deep', P, '<Child><div><p slot="a">b</p></div></Child>', 'A slot attribute on an element that is not a direct child of the component around it');
	add('attr-placement-block', P, '<Child>{#if e}<p slot="a">b</p>{/if}</Child>', 'A slot attribute on an element in a block of the content of a component');
	add('attr-placement-svelte-element', P, "<div><svelte:element this={'p'} slot={e} /></div>", 'A slot attribute on svelte:element outside of a component');
	add('attr-placement-svelte-component', P, '<x-y><svelte:component this={Child}><div><p slot="a">b</p></div></svelte:component></x-y>', 'A slot attribute on an element that is not a direct child of svelte:component, inside a custom element');
	add('attr-placement-valid', P, "{#snippet s()}<p slot=\"a\">b</p><i slot=\"a\">c</i>{/snippet}\n<x-y><p slot={e}>b</p><div><p slot=\"a\">b</p><p slot>c</p></div></x-y>\n<b is=\"x-y\"><i slot=\"{e}\">b</i></b>\n<svelte:element this={'p'}>{#if e}<p slot={e}>b</p>{/if}</svelte:element>\n<Child><x-y><p slot=\"a\">b</p></x-y></Child>\n<Child slot=\"a\" />\n<div><Child slot={e} /></div>\n<Child><div><Child slot=\"a\" /></div></Child>", 'slot attributes that are ordinary attributes: in a snippet block, a custom element and svelte:element, and on components that are not children of a component');
	add('attr-placement-fragment-deep', P, '<Child><svelte:component this={Child}><svelte:element this={"p"}>a</svelte:element><div><svelte:element this={"p"} slot="a" /></div></svelte:component></Child>', 'A slot attribute on svelte:element that is not a direct child of svelte:component', RUNES);
	add('attr-placement-self-deep', P, '{#if e}<svelte:self>{#key e}<i slot="a">b</i>{/key}</svelte:self>{/if}', 'A slot attribute on an element in a block of the content of svelte:self');
	const free = '<svelte:component this={Child} slot="a" />\n<div><svelte:component this={Child} slot={e} /></div>\n<Child><div><svelte:component this={Child} slot /></div>{#if e}<svelte:self slot="a" /><Child slot={e} />{/if}</Child>\n{#if e}<svelte:self slot={e} /><p><svelte:self slot="{e}b" /></p>{/if}';
	add('attr-placement-component-elements', P, free, 'slot attributes of svelte:component and svelte:self that are not direct children of a component element are only props');
	add('attr-placement-component-elements-runes', P, free, 'slot attributes of svelte:component and svelte:self that are not direct children of a component element are only props, in runes mode', RUNES);

	const D = 'slot-attr.early.duplicate';
	add('attr-duplicate', D, '<Child><p slot="a">b</p><i slot="a">c</i></Child>', 'Two regular elements for the same slot', RUNES);
	add('attr-duplicate-reference', D, '<Child><p slot="a">b</p>c<p slot="b">b</p><svelte:fragment slot="&#97;">d</svelte:fragment></Child>', 'A regular element and svelte:fragment for the same slot, whose name is written with a character reference, with other children between them');
	add('attr-duplicate-components', D, '<svelte:component this={Child}><Child slot="a" /><svelte:component this={Child} slot="a" /></svelte:component>', 'A component and svelte:component for the same slot of svelte:component');
	add('attr-duplicate-svelte-element', D, "<Child><svelte:element this={'p'} slot=\"a\" /><svelte:self slot=\"a\" /></Child>", 'svelte:element and svelte:self for the same slot');
	add('attr-duplicate-valid', D, '<Child><p slot="a">b</p><p slot="A">b</p><p slot="b">b</p><slot slot="a" /><Child slot="c"><p slot="a">b</p></Child></Child>\n<Child><p slot="a">b</p></Child>', 'Different slot names, a slot element with the same slot attribute, and the same slot name in different components');

	const F = 'slot-attr.early.default-duplicate';
	const d = '<p slot="default">a</p>';
	for (const [key, other, what, options] of /** @type {Array<[string, string, string, any?]>} */ ([
		['text', 'b', 'a text', RUNES],
		['nbsp', '&nbsp;', 'a no-break space, which is not white space'],
		['comment', '<!-- b -->', 'a comment'],
		['expression', '{e}', 'an expression tag'],
		['block', '{#if e}b{/if}', 'a block'],
		['snippet', '{#snippet b()}c{/snippet}', 'a snippet block'],
		['element', '<i>b</i>', 'an element without a slot attribute'],
		['fragment', '<svelte:fragment>b</svelte:fragment>', 'svelte:fragment without a slot attribute'],
		['component', '<Child slot="s" />', 'a component with a slot attribute'],
		['svelte-element', "<svelte:element this={'i'} slot=\"s\" />", 'svelte:element with a slot attribute'],
		['slot-element', '<slot slot="default" />', 'a slot element with slot="default"']
	])) add(`attr-default-${key}`, F, `<Child>${d}${other}</Child>`, `slot="default" next to ${what}`, options);
	add('attr-default-before', F, '<svelte:component this={Child}>b<svelte:fragment slot="default">a</svelte:fragment></svelte:component>', 'svelte:fragment with slot="default" after a text in svelte:component');
	add('attr-default-valid', F, `<Child>\n\t${d}\n\t<i slot="s">b</i>\n\t<svelte:fragment slot="t">c</svelte:fragment>\n\t&#12;&#32;&#9;\n</Child>\n<Child><svelte:fragment slot="default">b</svelte:fragment></Child>\n<Child><p slot="Default">b</p>c</Child>`, 'slot="default" next to white space (with a form feed), a regular element and svelte:fragment with slot attributes');
}

// ---- svelte:fragment ----------------------------------------------------------------------------
{
	const P = 'fragment.early.placement';
	add('fragment-placement-top', P, '<svelte:fragment>a</svelte:fragment>', 'svelte:fragment at the top level', RUNES);
	add('fragment-placement-element', P, '<Child><p><svelte:fragment>a</svelte:fragment></p></Child>', 'svelte:fragment in a regular element in a component');
	add('fragment-placement-block', P, '<Child>{#if e}<svelte:fragment>a</svelte:fragment>{/if}</Child>', 'svelte:fragment in a block in a component');
	add('fragment-placement-svelte-self', P, '{#if e}<svelte:self><svelte:fragment>a</svelte:fragment></svelte:self>{/if}', 'svelte:fragment as a child of svelte:self');
	const A = 'fragment.early.attribute';
	for (const [key, item, options] of /** @type {Array<[string, string, any?]>} */ ([
		['spread', '{...v}'], ['on', 'on:click={f}'], ['bind', 'bind:v={v}'], ['class', 'class:a={e}'], ['style', 'style:color="red"', RUNES], ['use', 'use:f'], ['transition', 'transition:f'], ['attachment', '{@attach f}', RUNES]
	])) add(`fragment-item-${key}`, A, `<Child><svelte:fragment ${item}>a</svelte:fragment></Child>`, `${item} on svelte:fragment`, options);
	add('fragment-valid', A, '<Child><svelte:fragment slot="s" a="b" {e} let:x>{x}</svelte:fragment><svelte:fragment>a</svelte:fragment></Child>\n<svelte:component this={Child}><svelte:fragment let:x>{x}</svelte:fragment></svelte:component>', 'svelte:fragment with attributes and let: directives in a component and in svelte:component');
}

// ---- svelte:component ---------------------------------------------------------------------------
{
	const M = 'svelte-component.early.missing-this';
	add('component-missing-this', M, '<svelte:component a="b" />', 'svelte:component without a this attribute', RUNES);
	add('component-missing-this-spread', M, '<svelte:component {...v} bind:this={v} />', 'svelte:component with a spread attribute and bind:this but no this attribute');
	const I = 'svelte-component.early.invalid-this';
	for (const [key, item, what, options] of /** @type {Array<[string, string, string, any?]>} */ ([
		['no-value', 'this', 'no value', RUNES], ['text', 'this=Child', 'an unquoted text'], ['empty', 'this=""', 'an empty quoted value'],
		['mixed', 'this="a{Child}"', 'text and an expression'], ['two', 'this="{Child}{Child}"', 'two expressions'], ['space', 'this="{Child} "', 'an expression and a space']
	])) add(`component-this-${key}`, I, `<svelte:component ${item} />`, `The this attribute of svelte:component with ${what}`, options);
	add('component-this-valid', I, '<svelte:component this={Child} />\n<svelte:component this="{Child}" />\n<svelte:component this={e && Child} />', 'The this attribute of svelte:component with one expression, unquoted or quoted');
	const W = 'svelte-component.deprecated';
	const t = '<svelte:component this={Child} />\n<Child><p slot="s"><svelte:component this={Child} /></p></Child>\n<!-- svelte-ignore svelte_component_deprecated -->\n<svelte:component this={Child} />';
	add('component-deprecated-runes', W, t, 'The warning for each svelte:component in runes mode, but not for an ignored one', RUNES);
	add('component-deprecated-legacy', W, t, 'No warning for svelte:component in legacy mode');
}

// ---- svelte:self --------------------------------------------------------------------------------
{
	const P = 'svelte-self.early.placement';
	for (const [key, t, what, options] of /** @type {Array<[string, string, string, any?]>} */ ([
		['top', '<svelte:self />', 'at the top level', RUNES],
		['element', '<div><p><svelte:self /></p></div>', 'in regular elements'],
		['key', '{#key e}<svelte:self />{/key}', 'in a key block'],
		['await', '{#await v}a{:then x}<svelte:self />{/await}', 'in an await block'],
		['boundary', '<svelte:boundary><svelte:self /></svelte:boundary>', 'in svelte:boundary'],
		['svelte-element', "<svelte:element this={'p'}><svelte:self /></svelte:element>", 'in svelte:element'],
		['after', '{#if e}a{/if}<Child />{#each [e] as x}{x}{/each}<svelte:self />', 'after blocks and a component, not in them']
	])) add(`self-${key}`, P, t, `svelte:self ${what}`, options);
	const t = '{#if e}<svelte:self />{:else}<p>{#key e}<svelte:self />{/key}</p>{/if}\n{#each [e] as x}<svelte:self {x} />{:else}<svelte:self />{/each}\n{#snippet s()}<svelte:boundary><svelte:self /></svelte:boundary>{/snippet}\n<Child><div><svelte:self /></div></Child>\n<!-- svelte-ignore svelte_self_deprecated -->\n{#if e}<svelte:self><svelte:self /></svelte:self>{/if}';
	add('self-valid-legacy', P, t, 'svelte:self in an if block, an each block, a snippet block, a component and svelte:self, directly or deeper, without a warning in legacy mode');
	add('self-deprecated-runes', 'svelte-self.deprecated', t, 'The warning for each svelte:self in runes mode, but not for ignored ones', RUNES);
}

/** @param {Case} c */
function source(c) {
	const [, options, rest] = /** @type {RegExpExecArray} */ (/^(<svelte:options[^\n]*\n)?([^]*)$/.exec(c.template));
	return `${options ? `${options}\n` : ''}${c.module ? `<script module>\n${c.module}</script>\n\n` : ''}<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
${c.script}</script>

${rest}
`;
}

const CHILD = '<slot />\n<slot name="s" />\n';

// ---- the model ---------------------------------------------------------------------------------
/** The reference rejects `svelte:component` without a valid `this` while it parses. For such a case,
 * the oracle answers come from the source text with a component name of the same length. */
const standIn = cases.map((c) => /^component-(missing-this|this-(?!valid))/.test(c.name));
const inputs = cases.map((c, k) => convert(standIn[k] ? source(c).replaceAll('svelte:component', 'SvelteComponents') : source(c), c.options));
const parsed = await runAst(
	cases.map((c, k) => astItem(source(c), { fragments: inputs[k].syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);
/** @param {any[]} xs */
const run = (xs) => JSON.parse(execFileSync(BIN, ['check-slots'], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));
const ready = parsed.map((p, k) => {
	if (!p.ok) throw new Error(`${cases[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
	return { ...inputs[k], component: p.component };
});
const outs = run(ready);
const other = run(inputs.map((x, k) => (standIn[k] ? ready[k] : x)));

/** The spans of the elements in a tree. @param {any} x @param {string[]} out */
function elementSpans(x, out = []) {
	if (Array.isArray(x)) for (const y of x) elementSpans(y, out);
	else if (x && typeof x === 'object') {
		if (Array.isArray(x.attributes) && x.span) out.push(`${x.span.start}-${x.span.stop}`);
		for (const y of Object.values(x)) elementSpans(y, out);
	}
	return out;
}
// the hypothesis `DistinctElements` of the theorems
parsed.forEach((p, k) => {
	const spans = elementSpans(p.component.fragment);
	if (!spans.length && /<[a-zA-Z]/.test(cases[k].template.replace(/<svelte:options.*/, ''))) throw new Error(`${cases[k].name}: no element found`);
	if (new Set(spans).size !== spans.length) throw new Error(`${cases[k].name}: two elements have the same span`);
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
	const warnings = codes(r, 'warning');
	const same = [...warnings].sort().join() === codes(other[k], 'warning').sort().join();
	// a warning about the compile options, which `check-slots` does not compute (options.element.missing-custom-element)
	if (/<svelte:options customElement/.test(c.template) && !c.options.customElement) warnings.push('options_missing_custom_element');
	warnings.sort();
	if (errors.join() !== [...new Set(codes(other[k], 'error'))].join() || !same || r.mode !== other[k].mode)
		throw new Error(`${c.name}: the abstract syntax of convert.js gives ${JSON.stringify(other[k])}, that of the model ${JSON.stringify(r)}`);
	// the specification does not order early errors
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const outcome = errors[0] ?? (warnings.length ? `compile with ${[...new Set(warnings)].join(', ')}` : 'compile');
	stats[outcome] = (stats[outcome] ?? 0) + 1;
	const options = `\tcompileOptions: ${JSON.stringify(c.options)},\n`;
	const result = errors.length
		? `\tkind: 'compile-error',\n${options}\terror: { code: '${errors[0]}' }\n`
		: `\tkind: 'compile',\n${options}\twarnings: ${JSON.stringify(warnings)}\n`;
	files.set(`${c.name}/main.svelte`, source(c));
	files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic, Annex D, \`check-slots\`; mode ${r.mode}). Do not edit: regenerate.\n` +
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
