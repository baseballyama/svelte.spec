#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-91-annex-b-legacy-03) for the diagnostics of
 * legacy script rules (sec-legacy-reactive-warnings, sec-legacy-props-warnings), for the scope of
 * `$$props` and `$$restProps` (legacy.props.dollar-props-scope) and for the options `immutable` and
 * `accessors` (sec-legacy-immutable, sec-legacy-accessors) from two commands of the Lean models
 * (formal/lean/SvelteStatic/Pkg91AnnexBLegacy03*.lean):
 *
 * - `svelte-model check-legacy-script` gives the diagnostics of a component and the bindings of
 *   `$$props` and `$$restProps`. The script also reads the hypotheses of the theorems and fails if
 *   one is false for a generated component, or if a theorem is;
 * - `svelte-model legacy-options` gives the options of a component, the properties of its instance
 *   exports object, and its DOM after a sequence of operations;
 * - `svelte-model script-labels` (formal/lean/SvelteReactivity/Pkg01SourceText02Labels*.lean) gives the
 *   output of an instance script with labelled statements.
 *
 * - `svelte-model legacy-props` (formal/lean/SvelteLegacy/LegacyFullCommand.lean) gives the runs of the
 *   update callbacks of a child, which is immutable or not, when its parent mutates an object prop.
 *
 * - placement-*, dependency-*, unused-*: the three warnings, and the cases without them;
 * - runes-*: labelled statements and export specifiers in runes mode;
 * - props-*: references to `$$props` and `$$restProps`;
 * - deprecated-*: the attributes of `<svelte:options>` and the compile options in both modes;
 * - options-*, exports-*, child-*: the behavior of instances.
 *
 * Not generated, because the reference deviates: an export specifier of a class
 * (legacy.props.specifier-class); a statement labelled `$` in a function in a reactive statement, which
 * is warned about twice (sec-annex-f-reactive-class-twice has the same cause); one in the pattern of an
 * each or await block (sec-annex-f-block-pattern-unchecked); a prop declared again with `var`, which is
 * not warned about; and the value of a
 * reference to a binding of a nested scope with the name `$$props`, which gives the props.
 *
 * node tools/lean-packages/91-annex-b-legacy-03.js [--check]
 *
 * The model binary is formal/lean/.lake/build/bin/svelte-model, or SVELTE_MODEL_BIN.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';
import { codesInput } from '../lean-check/codes.js';
import { extInput } from '../lean-check/es.js';
import { sideTable, declarations } from '../lean-check/unified.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-91-annex-b-legacy-03';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/**
 * @typedef {{ module?: string, instance?: string, template?: string, element?: string }} Part
 * @typedef {{ name: string, num: number } | { name: string, ref: number }} Value
 * @typedef {{ assign: [string, number] } | { same: [string, number] } | { write: [string, number] }} Op
 * @typedef {{ heap?: number[], init: Value[], parent?: Value[], ops: Op[] }} Program
 * @typedef {Part & { name: string, options?: any, spec: string[], description: string,
 *   program?: Program, texts?: string[], labels?: any, child?: string[] }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {Case} c */
const add = (c) => cases.push(c);
const RUNES = { runes: true };

/** The parent of the child-* tests, which is not immutable. */
const PARENT = `<svelte:options immutable={false} />

<script>
	import Child from './Child.svelte';
	let obj = { x: 0 };
</script>

<button id="mutate" onclick={() => (obj.x += 1)}>mutate</button>
<button id="replace" onclick={() => (obj = { x: obj.x + 1 })}>replace</button>
<p>{obj.x}</p>
<Child {obj} />
`;

/** @param {Part} p */
function source(p) {
	const script = (/** @type {string} */ attrs, /** @type {string} */ s) => `<script${attrs}>\n${s.replace(/^(?=.)/gm, '\t')}\n</script>\n\n`;
	return (p.element ? `${p.element}\n\n` : '') + (p.module ? script(' module', p.module) : '') + (p.instance ? script('', p.instance) : '') + `${p.template ?? '<p>text</p>'}\n`;
}

// ---- legacy.reactive.invalid-placement, legacy.reactive.runes-invalid --------------------------
const PLACEMENT = ['legacy.reactive.invalid-placement'];
const RUNES_LABEL = ['legacy.reactive.runes-invalid'];
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['blocks', { instance: 'let x = 0;\n{\n\t$: x = 1;\n}\nif (x) $: x = 2;\nfor (const i of [1]) {\n\t$: x = i;\n}\nother: $: x = 4;' }, 'in blocks and in another labelled statement of the instance script'],
	['functions', { instance: 'let x = 0;\nfunction f() {\n\t$: x = 1;\n}\nconst g = () => {\n\t$: x = 2;\n};\nclass A {\n\tm() {\n\t\t$: x = 3;\n\t}\n}' }, 'in functions and a method of the instance script'],
	['module', { module: 'let x = 0;\n$: x = 1;\nfunction f() {\n\t$: x = 2;\n}' }, 'in the module script, at its top level and in a function'],
	['handlers', { instance: 'let x = 0;', template: '<button on:click={() => {\n\t$: x = 1;\n}}>a</button>\n<p onclick={function () {\n\t$: x = 2;\n}}>{x}</p>' }, 'in the event handlers of the template'],
	['template', { instance: 'let x = 0;', template: '{(() => {\n\t$: x = 1;\n})()}\n{#each (() => {\n\t$: return [1];\n})() as i}{i}{/each}\n{#if (() => {\n\t$: return x;\n})()}a{/if}\n{@html (() => {\n\t$: return "b";\n})()}\n<p {...(() => {\n\t$: return {};\n})()} style:color={(() => {\n\t$: return "red";\n})()}></p>' }, 'in functions of tags, block heads, a spread attribute and a directive']
]))
	for (const runes of [false, true]) {
		// `on:` and `onclick` cannot be mixed in runes mode
		const q = runes && p.template ? { ...p, template: p.template.replace('on:click', 'onclick') } : p;
		add({ ...q, name: `${runes ? 'runes-label' : 'placement'}-${name}`, options: { runes }, spec: runes ? RUNES_LABEL : PLACEMENT, description: `${runes ? 'Runes' : 'Legacy'} mode and statements with the label $ ${what}` });
	}
add({ name: 'placement-reactive', instance: 'let x = 0;\nlet y;\n$: y = x;\n$: if (y) {\n\tconsole.debug(y);\n}\n$: {\n\tconst f = () => {\n\t\t$$: x = 1;\n\t};\n\tf();\n}', template: '{y}', spec: PLACEMENT, description: 'Reactive statements, and a label $$ in a function, are not warned about' });
add({
	name: 'placement-runs-once',
	options: { runes: false },
	instance: 'let x = 1;\n{\n\t$: console.log(x);\n}\na: $: console.log(x + 10);',
	template: '<button onclick={() => (x = 5)}>set</button>\n<p>{x}</p>',
	labels: { runes: false, vals: [1], items: [{ body: { block: [{ label: ['$', { log: { v: 0 } }] }] } }, { label: 'a', body: { label: ['$', { log: { add: [{ v: 0 }, 10] } }] } }], ops: [{ flush: true }, { set: [0, 5] }, { flush: true }] },
	spec: PLACEMENT,
	description: 'A nested statement with the label $ in legacy mode runs once, when it is reached, and not again when state that it reads changes'
});
add({
	name: 'placement-module-runs-once',
	options: { runes: false },
	module: 'let x = 1;\n{\n\t$: console.log(x);\n}\n$: console.log(x + 10);',
	template: '<button onclick={() => (x = 5)}>set</button>',
	// in no mode is a label of the module script reactive, so `runes` (no label is) describes it
	labels: { runes: true, vals: [1], items: [{ body: { block: [{ label: ['$', { log: { v: 0 } }] }] } }, { label: '$', body: { log: { add: [{ v: 0 }, 10] } } }], ops: [{ flush: true }, { set: [0, 5] }, { flush: true }] },
	spec: PLACEMENT,
	description: 'Statements with the label $ in the module script, nested and at its top level, run once, when the module is evaluated'
});
add({ name: 'placement-ignored', instance: 'let x = 0;\n{\n\t// svelte-ignore reactive_declaration_invalid_placement\n\t$: x = 1;\n\t$: x = 2;\n}', spec: PLACEMENT, description: 'A svelte-ignore comment suppresses the warning of the next statement only' });
add({
	name: 'placement-ignored-template',
	instance: 'let x = 0;',
	template: `<!-- svelte-ignore reactive_declaration_invalid_placement -->
<button on:click={() => {
	$: x = 1;
}}>a</button>
<button on:click={() => {
	$: x = 2;
}}>b</button>
<!-- svelte-ignore reactive-declaration-invalid-placement -->
<div>
	{#if x}
		{(() => {
			$: return x;
		})()}
	{/if}
</div>
<!-- svelte-ignore export_let_unused -->
<p title={(() => {
	$: return "c";
})()}></p>`,
	spec: [...PLACEMENT, 'markup.ignore.suppress'],
	description: 'A svelte-ignore comment of the template suppresses the warning in the next node and the nodes in it, not in later nodes, and only for the listed code'
});
add({ name: 'placement-positions', instance: 'let x = 0;\nswitch (1) {\n\tcase 1:\n\t\t$: x = 1;\n}\ntry {\n\t$: x = 2;\n} catch {\n\t$: x = 3;\n} finally {\n\t$: x = 4;\n}\nclass A {\n\tstatic {\n\t\t$: x = 5;\n\t}\n\tf = () => {\n\t\t$: x = 6;\n\t};\n}\nfunction d(a = () => {\n\t$: x = 7;\n}) {\n\treturn a;\n}', template: '{#snippet s(a = (() => {\n\t$: return 1;\n})())}{a}{/snippet}\n{@render s((() => {\n\t$: return 2;\n})())}\n{#key (() => {\n\t$: return x;\n})()}b{/key}', spec: PLACEMENT, description: 'Legacy mode and statements with the label $ in switch, try, catch and finally, in a static block, a class field and a parameter default, and in a snippet parameter, a render tag and a key block' });
add({
	name: 'runes-label-runs-once',
	options: RUNES,
	instance: 'let x = $state(1);\n{\n\t$: console.log(x);\n}\na: $: console.log(x + 10);',
	template: '<button onclick={() => (x = 5)}>set</button>\n<p>{x}</p>',
	labels: { runes: true, vals: [1], items: [{ body: { block: [{ label: ['$', { log: { v: 0 } }] }] } }, { label: 'a', body: { label: ['$', { log: { add: [{ v: 0 }, 10] } }] } }], ops: [{ flush: true }, { set: [0, 5] }, { flush: true }] },
	spec: RUNES_LABEL,
	description: 'A nested statement with the label $ in runes mode runs once, when it is reached, and not again when state that it reads changes'
});
add({ name: 'runes-label-class', instance: 'let n = $state(0);\nclass A {\n\ta = $state(1);\n\tconstructor() {\n\t\t$: this.a = 2;\n\t\tthis.b = $state(3);\n\t\t{\n\t\t\t$: this.b = 4;\n\t\t}\n\t}\n\tm() {\n\t\t$: n = 1;\n\t}\n}\nconst a = new A();', template: '{a.a}{n}', options: RUNES, spec: RUNES_LABEL, description: 'Statements with the label $ in the constructor and a method of a class with state fields are no error in runes mode' });
add({ name: 'runes-label-class-error', instance: 'class A {\n\tconstructor() {\n\t\t$: this.b = 4;\n\t\tthis.b = $state(3);\n\t}\n}\nnew A();', options: RUNES, spec: ['state.field.invalid-assignment'], description: 'A statement with the label $ does not hide an assignment before the declaration of a state field: the label changes no error of a class' });
add({ name: 'runes-label-top', instance: 'let x = 0;\n$: x = 1;\n{\n\t$: x = 2;\n}', options: RUNES, spec: RUNES_LABEL, description: 'In runes mode only the statement with the label $ at the top level of the instance script is an error' });
add({ name: 'runes-label-inferred', module: 'let y;\n$: y = 1;', instance: 'let x = $state(0);\n{\n\t$: x = 2;\n}', template: '{x}', spec: RUNES_LABEL, description: 'Statements with the label $ in a component that a rune puts in runes mode' });

// ---- legacy.reactive.module-dependency ---------------------------------------------------------
const DEPENDENCY = ['legacy.reactive.module-dependency'];
add({ name: 'dependency-references', module: 'let a = { n: 0 };\nlet b = 0;\nexport function set(v) {\n\ta = v;\n\tb += 1;\n}', instance: 'let x, y;\n$: x = a.n + b;\n$: {\n\tconst f = () => a;\n\ty = f();\n}\n$: b = 2;\nconst z = b;', template: '{x}{y}{z}{a}', spec: DEPENDENCY, description: 'One warning for each reference in a reactive statement to a module binding that is reassigned: in an expression, in a function, and as the target of an assignment; none outside reactive statements' });
for (const [name, p, what] of /** @type {Array<[string, Part, string]>} */ ([
	['instance', { instance: 'let x;\n$: x = a;\nfunction f() {\n\ta++;\n}', template: '<button on:click={f}>{x}</button>' }, 'the instance script'],
	['template', { instance: 'let x;\n$: x = a;', template: '<button on:click={() => (a = 1)}>{x}</button>' }, 'the template'],
	['bind', { instance: 'let x;\n$: x = a;', template: '<input bind:value={a} />{x}' }, 'a bind: directive'],
	['pattern', { instance: 'let x;\n$: x = a;\nfunction f() {\n\t[{ a }] = [{ a: 1 }];\n}', template: '<button on:click={f}>{x}</button>' }, 'a destructuring assignment']
]))
	add({ module: 'let a = 0;', ...p, name: `dependency-reassigned-${name}`, spec: DEPENDENCY, description: `A reactive statement reads a module binding that ${what} reassigns` });
add({ name: 'dependency-for-head', module: 'let a = 0;\nlet b = 0;\nlet c = 0;\nexport function set(l) {\n\tfor (a of l);\n\tfor ([b] of l);\n\tfor (const i of l) c = i;\n}', instance: 'let x;\n$: x = [a, b, c];', template: '{x}', spec: DEPENDENCY, description: 'The head of a for-of statement is no assignment expression: only the binding that an assignment in the body of the loop reassigns is warned about' });
add({ name: 'dependency-quiet', module: "import { tick } from 'svelte';\nlet a = 0;\nlet b = { n: 0 };\nlet c = 0;\nlet d = 0;\nconst e = 1;\nexport function set() {\n\tb.n = 1;\n\tc = 1;\n\td = 1;\n}", instance: 'let x;\nlet c = 1;\n$: x = [a, b, c, e, tick, ((d) => d)(1)];\n{\n\tlet a = 1;\n\ta = 2;\n}', template: '{x}', spec: DEPENDENCY, description: 'No warning for a module binding that is never reassigned, only mutated, constant or imported, for a shadowed name, or for a reassigned variable of a block with the same name' });

// ---- legacy.props.unused -----------------------------------------------------------------------
const UNUSED = ['legacy.props.unused'];
add({ name: 'unused-declarations', instance: 'export let a, b = 1;\nexport var c;\nexport let { d, e: [f] } = { d: 1, e: [2] };\nlet g;\nlet h;\nexport { g, h as i };', template: '{b}{f}', spec: UNUSED, description: 'One warning for each declared prop without a reference: a, c, d, g and h' });
add({ name: 'unused-two-specifiers', instance: 'let a;\nexport { a, a as b };\nexport let c;\nexport { c as d };', spec: UNUSED, description: 'A variable that several exports declare as a prop is warned about once' });
add({ name: 'unused-used', instance: 'export let a, b, c, d, e, f, g = f;\n$: console.debug(a);\nfunction h() {\n\treturn b;\n}\nc = 1;', template: '{d}\n<input bind:value={e} />\n<p title={g} on:click={h}></p>', spec: UNUSED, description: 'A reference in a reactive statement, in a function, as an assignment target, in the template, in a bind: directive or in the initializer of another prop' });
add({ name: 'unused-store', instance: "import { writable } from 'svelte/store';\nexport let a = writable(1);\nexport let b = writable(1);", template: '{$a}', spec: UNUSED, description: 'The store subscription $a is a use of the prop a' });
add({ name: 'unused-bound-dollar', instance: 'export let a;', template: '{#each [1] as $a}{$a}{/each}', spec: UNUSED, description: 'A reference to an each block context named $a is not a store subscription of the prop a' });
add({ name: 'unused-shadowed', instance: 'export let a;\nexport let b;\nfunction f(b) {\n\treturn b;\n}', template: '{#each [1] as a}{a}{f(a)}{/each}{{ a: 1 }.a}', spec: UNUSED, description: 'A reference to another binding with the name of the prop, or a property name, is not a use' });
add({ name: 'unused-exports', instance: 'export const a = 1;\nexport function b() {}\nexport class C {}\nconst d = 1;\nexport { d, d as e };', spec: UNUSED, description: 'Exports that are not props are not warned about' });
add({ name: 'unused-ignored', instance: '// svelte-ignore export_let_unused\nexport let a;\nexport let b;', spec: UNUSED, description: 'A svelte-ignore comment suppresses the warning of the next declaration only' });

// ---- legacy.props.runes-invalid ----------------------------------------------------------------
const RUNES_EXPORT = ['legacy.props.runes-invalid'];
add({ name: 'runes-specifier', instance: 'let a = 1;\nlet b = $state(2);\nlet { c } = { c: 1 };\nvar d;\nlet e = $state.raw(3);\nexport { a, b as x, c, d };\nexport { e, a as y };', options: RUNES, spec: RUNES_EXPORT, description: 'Export specifiers of let bindings in runes mode, without a reference to them' });
add({ name: 'runes-specifier-runes', instance: 'let { p, q = $bindable(1), ...r } = $props();\nlet d = $derived(p);\nlet e = $derived.by(() => p);\nlet s = $state(0);\nfunction f() {\n\ts += 1;\n}\nexport { p, q, r, d, e, s, f };', template: '{q}', options: RUNES, spec: RUNES_EXPORT, description: 'Export specifiers of props, deriveds and reassigned state in the instance script' });
add({ name: 'runes-specifier-inferred', instance: 'let a = $state(1);\nlet b = 1;\nexport { a, b };', template: '{a}', spec: RUNES_EXPORT, description: 'Export specifiers of let bindings in a component that a rune puts in runes mode' });
add({ name: 'runes-export-let', instance: 'let a = 1;\nexport { a };\nexport let b = 1;', options: RUNES, spec: RUNES_EXPORT, description: 'In runes mode the export let declaration is an error and the export specifier is not' });

// ---- legacy.props.dollar-props-scope -----------------------------------------------------------
const PROPS = ['legacy.props.dollar-props-scope'];
for (const [name, template, what] of [
	['direct', '{#snippet s()}{$$props.a}{/snippet}', 'references $$props'],
	['rest', '{#snippet s()}<p {...$$restProps}></p>{/snippet}', 'references $$restProps'],
	['transitive', '{#snippet s()}{@render t()}{/snippet}\n{#snippet t()}{#if true}<button on:click={() => $$props.a}>a</button>{/if}{/snippet}', 'renders a snippet that references $$props in a function'],
	['partly-shadowed', '{#snippet s()}{#each [1] as $$props}{$$props}{/each}{$$props.a}{/snippet}', 'references $$props inside and outside a scope that shadows it'],
	['shadowed', '{#snippet s($$props)}{$$props.a}{#each [1] as $$restProps}{$$restProps}{/each}{(($$restProps) => $$restProps)(1)}{/snippet}', 'references only a parameter $$props and other shadowing bindings'],
	['cycle', '{#snippet s(n)}{#if n}{@render t(n - 1)}{/if}{/snippet}\n{#snippet t(n)}{@render s(n)}{/snippet}', 'renders a snippet that renders it, without a reference to the two names'],
	['other', '{#snippet s()}{@render t()}{/snippet}\n{#snippet t()}a{/snippet}\n{$$props.a}{$$restProps.b}', 'references neither, in a component that does']
])
	add({ name: `props-snippet-${name}`, module: 'export { s };', template, spec: PROPS, description: `An exported snippet that ${what}` });
add({ name: 'props-resolution', instance: "const own = $$props.a;\nconst rest = $$restProps.b;", template: "<p>{own}</p>\n<p>{rest}</p>\n<p>{$$props.a}</p>\n{#each [{ b: 'inner' }] as $$restProps}\n\t<p>{$$restProps.b}</p>\n\t<p>{$$props.b}</p>\n{/each}", texts: ['instance', 'instance', 'instance', 'inner', 'instance'], spec: PROPS, description: 'References to $$props and $$restProps denote the props of the instance, or the each block context that shadows $$restProps' });

// ---- legacy.accessors.deprecated, legacy.immutable.deprecated ----------------------------------
const DEPRECATED = ['legacy.accessors.deprecated', 'legacy.immutable.deprecated'];
for (const [name, element, options, what] of /** @type {Array<[string, string | undefined, any, string]>} */ ([
	['accessors', '<svelte:options accessors />', RUNES, 'The attribute accessors in runes mode'],
	['immutable', '<svelte:options immutable />', RUNES, 'The attribute immutable in runes mode'],
	['false', '<svelte:options runes accessors={false} immutable={false} />', {}, 'The attributes with the value false, in a component that svelte:options puts in runes mode'],
	['ignored', '<!-- svelte-ignore options_deprecated_accessors options_deprecated_immutable -->\n<svelte:options runes accessors immutable />', {}, 'A svelte-ignore comment before svelte:options does not suppress the warnings'],
	['legacy', '<svelte:options accessors immutable />', { runes: false }, 'The attributes in legacy mode are not warned about'],
	['option-legacy', undefined, { runes: false, accessors: true, immutable: true }, 'The compile options in legacy mode'],
	// a compiler may warn about a compile option once in its lifetime (Annex E), so a case expects no code twice
	['option-and-attribute', '<svelte:options accessors />', { runes: true, immutable: true }, 'The attribute accessors and the compile option immutable in runes mode, each with a warning']
]))
	add({ name: `deprecated-${name}`, element, options, spec: name.startsWith('option') ? [...DEPRECATED, 'options.compile.deprecated-warning'] : name === 'accessors' || name === 'immutable' ? [`legacy.${name}.deprecated`] : DEPRECATED, description: what });
add({ name: 'deprecated-inferred', element: '<svelte:options accessors immutable />', instance: 'let a = $state(1);', template: '{a}', spec: DEPRECATED, description: 'The attributes in a component that a rune puts in runes mode' });

// ---- legacy.immutable.svelte-options, legacy.accessors.svelte-options --------------------------
const OPTIONS = ['legacy.immutable.svelte-options', 'legacy.accessors.svelte-options', 'options.combine.element-wins'];
/** @type {Program} */
const legacyProgram = {
	heap: [1],
	init: [{ name: 'o', ref: 0 }, { name: 'p', num: 1 }, { name: 'r', num: 3 }],
	parent: [{ name: 'q', num: 10 }, { name: 'p', num: 11 }],
	// `same` is the last operation: whether an unrelated change shows a new `o.n` is not specified
	ops: [{ assign: ['p', 4] }, { write: ['q', 5] }, { write: ['q', 5] }, { write: ['r', 6] }, { same: ['o', 2] }]
};
for (const [name, element, options, what] of /** @type {Array<[string, string | undefined, any, string]>} */ ([
	['attributes', '<svelte:options immutable accessors />', {}, 'the attributes'],
	['attributes-over-false', '<svelte:options immutable={true} accessors={true} />', { immutable: false, accessors: false }, 'the attributes, with the compile options false'],
	['false-attributes', '<svelte:options immutable={false} accessors={false} />', { immutable: true, accessors: true }, 'the attributes with the value false, with the compile options true'],
	['compile', undefined, { immutable: true, accessors: true }, 'the compile options'],
	['mixed', '<svelte:options immutable />', { accessors: true }, 'the attribute immutable and the compile option accessors'],
	['none', undefined, {}, 'neither']
]))
	add({ name: `options-${name}`, element, options: { runes: false, ...options }, program: legacyProgram, spec: element ? OPTIONS : ['legacy.immutable.equality', 'legacy.accessors.option'].filter(() => name === 'compile').concat(name === 'none' ? ['legacy.state.equality', 'legacy.props.exports'] : []), description: `Assigning the same object and writing props through the instance, with ${what}` });
// the parent mutates and replaces an object that it passes to the child
for (const [name, element, options, what] of /** @type {Array<[string, string | undefined, any, string]>} */ ([
	['attribute', '<svelte:options immutable />', {}, 'the attribute immutable'],
	['false-attribute', '<svelte:options immutable={false} />', { immutable: true }, 'the attribute immutable={false} and the compile option true'],
	['compile', undefined, { immutable: true }, 'the compile option true'],
	['none', undefined, {}, 'neither']
]))
	add({ name: `child-${name}`, element, options: { runes: false, ...options }, child: ['mutate', 'replace', 'mutate'], instance: "import { beforeUpdate, afterUpdate } from 'svelte';\nexport let obj;\nbeforeUpdate(() => console.log('B'));\nafterUpdate(() => console.log('A'));", template: '<span>child</span>', spec: ['legacy.immutable.svelte-options', 'legacy.immutable.props'], description: `The update callbacks of a child when its parent, which is not immutable, mutates or replaces an object prop, with ${what}` });
add({ name: 'exports-runes', options: RUNES, program: { init: [{ name: 'p', num: 1 }, { name: 'r', num: 3 }], parent: [{ name: 'q', num: 10 }, { name: 'p', num: 11 }, { name: 'r', num: 12 }], ops: [{ assign: ['p', 4] }, { assign: ['r', 5] }] }, spec: RUNES_EXPORT, description: 'In runes mode the export specifiers of let bindings are exports with the current values, and the values that the parent passes under their names have no effect' });
add({ name: 'exports-runes-accessors', element: '<svelte:options runes accessors immutable />', program: { init: [{ name: 'p', num: 1 }], parent: [{ name: 'q', num: 10 }], ops: [{ assign: ['p', 4] }] }, spec: [...RUNES_EXPORT, 'legacy.accessors.runes'], description: 'In runes mode the attribute accessors does not make an exported let a prop' });

// the source text of a program: `p` is exported as `q` and `r` as itself
for (const c of cases) {
	if (!c.program) continue;
	const runes = !!c.options?.runes || !!c.element?.includes('runes');
	const lines = c.program.init.map((v) => {
		if ('ref' in v) return `let ${v.name} = { n: ${c.program?.heap?.[v.ref]} };`;
		return `let ${v.name} = ${runes ? `$state(${v.num})` : v.num};`;
	});
	const names = c.program.init.map((v) => v.name);
	c.instance = [...lines, `export { ${[names.includes('p') ? 'p as q' : '', names.includes('r') ? 'r' : ''].filter(Boolean).join(', ')} };`].join('\n');
	const buttons = c.program.ops.flatMap((o) => ('assign' in o ? [`<button onclick={() => (${o.assign[0]} = ${o.assign[1]})}>assign</button>`] : 'same' in o ? [`<button onclick={() => {\n\t${o.same[0]}.n = ${o.same[1]};\n\t${o.same[0]} = ${o.same[0]};\n}}>same</button>`] : []));
	c.template = [...buttons, ...c.program.init.map((v) => `<p>{${v.name}${'ref' in v ? '.n' : ''}}</p>`)].join('\n');
}

// ---- the models --------------------------------------------------------------------------------
/** @param {string} command @param {any} input */
const model = (command, input) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 29 }));

/** @type {string[]} */
const failures = [];
const names = cases.map((c) => c.name);
if (new Set(names).size !== names.length) throw new Error(`two cases have the same name: ${names.filter((n, i) => names.indexOf(n) !== i)}`);

const texts = cases.map(source);
const conv = cases.map((c, k) => convert(texts[k], c.options ?? {}));
const asts = await runAst(
	texts.map((text, k) => {
		const it = astItem(text, { fragments: conv[k].syntax.fragments });
		return { ...it, declarations: declarations(text, it) };
	}),
	{ command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } }
);
/** The entries of convert.js for the parameters of a snippet, with the parentheses that the model
 * includes in the fragment. @param {any} c */
function withParens(c) {
	const move = (/** @type {any[]} */ l) => l.flatMap((e) => (e.kind === 'parameters' ? [e, { ...e, span: { start: e.span.start - 1, stop: e.span.stop + 1 } }] : [e]));
	return { ...c, syntax: { ...c.syntax, fragments: move(c.syntax.fragments) }, static: { ...c.static, bound: move(c.static.bound) } };
}
const inputs = cases.map((c, k) => {
	if (!asts[k].ok) throw new Error(`${c.name}: the model rejects the source text: ${JSON.stringify(asts[k].error)}`);
	const base = { ...withParens(conv[k]), component: asts[k].component };
	return { ...codesInput(base, texts[k], c.options ?? {}, { filename: '/main.svelte', warnings: [] }), es: extInput(base, texts[k]).es, side: sideTable(texts[k]), ...c.program };
});
const outs = model('check-legacy-script', inputs);
const runs = model('legacy-options', inputs);

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
const count = (/** @type {string} */ k) => (stats[k] = (stats[k] ?? 0) + 1);
/** @param {any} o */
const objectText = (o) => JSON.stringify(o).replace(/"(\w+)":/g, '$1: ').replace(/,/g, ', ').replace(/\{/g, '{ ').replace(/\}/g, ' }');

cases.forEach((c, k) => {
	const out = outs[k];
	const run = runs[k];
	if (out.error || run.error) return failures.push(`${c.name}: ${out.error ?? run.error}`);
	for (const h of ['fit', 'treesOk', 'noDollarProps', 'ordinaryKept', 'nestedKept', 'snippetsAgree']) if (!out[h]) failures.push(`${c.name}: ${h} does not hold`);
	for (const h of ['distinct', 'asOption']) if (!run[h]) failures.push(`${c.name}: ${h} does not hold`);
	const errors = [...new Set(out.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code))];
	const warnings = out.diagnostics.filter((/** @type {any} */ d) => d.severity === 'warning').map((/** @type {any} */ d) => d.code).sort();
	// the specification does not order early errors
	if (errors.length > 1) failures.push(`${c.name}: several codes: ${errors}`);
	const runtime = !!c.program || !!c.texts || !!c.labels || !!c.child;
	if (runtime && errors.length) failures.push(`${c.name}: a runtime test with the error ${errors}`);
	const kind = errors.length ? 'compile-error' : runtime ? 'runtime' : 'compile';
	count(errors[0] ?? kind);
	for (const w of warnings) count(w);
	const options = Object.entries(c.options ?? {}).map(([k, v]) => `${k}: ${objectText(v)}`);
	const parts = [`\tspec: ${JSON.stringify(c.spec)}`, `\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)}`, `\tkind: '${kind}'`];
	// the module is evaluated before the logs of a hydration are captured
	if (runtime) parts.push(`\tmodes: [${c.module && c.labels ? "'client'" : "'client', 'hydrate'"}]`);
	if (options.length) parts.push(`\tcompileOptions: { ${options.join(', ')} }`);
	if (errors.length) parts.push(`\terror: { code: '${errors[0]}' }`);
	else parts.push(`\twarnings: ${JSON.stringify(warnings)}`);
	if (c.texts) {
		// each reference denotes the props of the instance or the binding that shadows them
		const scopes = out.propsRefs.map((/** @type {any} */ r) => r.scope);
		if (scopes.some((/** @type {any} */ s) => s !== 'instance' && s !== 'inner')) failures.push(`${c.name}: ${JSON.stringify(scopes)}`);
		const seen = [...new Map(out.propsRefs.map((/** @type {any} */ r) => [r.start, r.scope])).entries()].sort((a, b) => a[0] - b[0]).map((e) => e[1]);
		if (JSON.stringify(seen) !== JSON.stringify(c.texts)) failures.push(`${c.name}: the references resolve to ${JSON.stringify(seen)}`);
		parts.push(`\tprops: { a: 'instance', b: 'instance' }`);
		parts.push(`\ttest({ target, assert }) {\n\t\tassert.deepEqual(\n\t\t\t[...target.querySelectorAll('p')].map((p) => p.textContent),\n\t\t\t${JSON.stringify(seen)}\n\t\t);\n\t}`);
	}
	if (c.labels) {
		const r = model('script-labels', c.labels);
		if (!r.ordinary || r.ops.some((/** @type {number[]} */ l) => l.length)) failures.push(`${c.name}: the output is ${JSON.stringify(r)}`);
		parts.push(`\ttest({ target, assert, flushSync, logs }) {\n\t\tassert.deepEqual(logs.splice(0), ${JSON.stringify(r.mount)});\n\t\ttarget.querySelector('button').click();\n\t\tflushSync();\n\t\tassert.deepEqual(logs, ${JSON.stringify(r.ops.flat())});${c.module ? '' : `\n\t\tassert.equal(target.querySelector('p').textContent, '${r.vals[0]}');`}\n\t}`);
	}
	if (c.program) {
		const { init, parent = [], ops } = c.program;
		const all = [...new Set(['o', 'p', 'q', 'r', ...run.keys])].sort();
		const lines = [`const buttons = target.querySelectorAll('button');`, `const texts = () => [...target.querySelectorAll('p')].map((p) => p.textContent);`];
		/** @param {any} s */
		const state = (s) => {
			const texts = init.map((v) => String(s.shown[v.name]));
			lines.push(`assert.deepEqual(texts(), ${JSON.stringify(texts)});`);
			for (const [key, v] of Object.entries(s.read)) lines.push(`assert.equal(instance.${key}, ${v});`);
		};
		lines.push(`assert.deepEqual(${JSON.stringify(all)}.filter((k) => k in instance), ${JSON.stringify([...run.keys].sort())});`);
		state(run.states[0]);
		let b = 0;
		ops.forEach((o, i) => {
			if ('write' in o) lines.push(`instance.${o.write[0]} = ${o.write[1]};`);
			else lines.push(`buttons[${b++}].click();`);
			lines.push('flushSync();');
			state(run.states[i + 1]);
		});
		parts.push(`\tprops: { ${parent.map((v) => `${v.name}: ${'num' in v ? v.num : 'undefined'}`).join(', ')} }`);
		parts.push(`\ttest({ target, assert, flushSync, instance }) {\n${lines.map((l) => `\t\t${l}`).join('\n')}\n\t}`);
	}
	if (c.child) {
		// `replace` has the same result for both kinds of child, `mutate` has not
		const r = model('legacy-props', { immutable: run.view.immutable, ops: c.child, fuel: 50 });
		const lines = [`assert.deepEqual(logs.splice(0), ${JSON.stringify(r.init)});`];
		c.child.forEach((o, i) => lines.push(`target.querySelector('#${o}').click();`, 'flushSync();', `assert.deepEqual(logs.splice(0), ${JSON.stringify(r.steps[i])});`, `assert.equal(target.querySelector('p').textContent, '${i + 1}');`));
		parts.push(`\ttest({ target, assert, flushSync, logs }) {\n${lines.map((l) => `\t\t${l}`).join('\n')}\n\t}`);
		files.set(`${c.name}/Child.svelte`, texts[k]);
	}
	files.set(`${c.name}/main.svelte`, c.child ? PARENT : texts[k]);
	files.set(`${c.name}/test.js`, `// Generated by tools/lean-packages/91-annex-b-legacy-03.js from the Lean models\n// (formal/lean/SvelteStatic, \`check-legacy-script\`${c.program ? ' and \`legacy-options\`' : c.child ? ' and formal/lean/SvelteLegacy, \`legacy-props\`' : ''}; ${out.mode} mode). Do not edit: regenerate.\nimport { defineTest } from '#harness';\n\nexport default defineTest({\n${parts.join(',\n')}\n});\n`);
});
if (failures.length) {
	console.error(failures.join('\n'));
	process.exit(1);
}

// ---- the files ---------------------------------------------------------------------------------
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
	console.log(`${NAME}: ${names.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: names.length, ...stats }, null, 1));
}
