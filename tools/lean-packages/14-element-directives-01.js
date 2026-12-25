#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-14-element-directives-01) for the `use:`,
 * `class:` and `style:` directives and attach tags (chapter 14) from the Lean models.
 *
 * Static families: the expected outcome is what `svelte-model element-directives` reports (`check`
 * of formal/lean/SvelteStatic with the awaits computed from syntax trees, the function that the
 * theorems of Pkg14ElementDirectives01Rules.lean are about):
 *
 * - name-*: names, empty and not (use.name.missing, class.name.missing, style.name.missing);
 * - value-*: forms of values (use.value.invalid, class.value.invalid);
 * - host-*: the directives on components and on elements (use.component, class.component,
 *   style.component);
 * - modifiers-*: lists of modifiers of `style:` (style.modifier.invalid);
 * - duplicate-*: items with the same name in one start tag (style.duplicate);
 * - await-*: `await` in parameter and attachment expressions, inside and outside nested functions,
 *   with and without `experimental.async` (use.await, attach.await);
 * - attach-*: sequence expressions in attach tags (attach.component.sequence);
 * - reference-*: the names of actions as references: the warnings `export_let_unused` (legacy mode)
 *   and `non_reactive_update` (runes mode) for a variable that the name denotes, or that a binding
 *   nearer to the element shadows (use.name.scope: "counts as a reference to the binding it
 *   resolves to").
 *
 * Runtime families: the expected attributes, evaluations and calls are those that `svelte-model
 * directive-values` computes (formal/lean/SvelteRender/Pkg14ElementDirectives01*.lean):
 *
 * - sequence-*: the value of an unparenthesized sequence expression in a directive or attach tag
 *   (use.sequence, class.sequence, style.sequence, attach.element.sequence);
 * - scope-*: the binding that the first part of the name of an action denotes (use.name.scope).
 *
 * The component of the inputs is the abstract syntax that the model constructs from its own parse
 * of the source text (`svelte-model ast`); the answers of the JavaScript oracles come from
 * tools/lean-check/convert.js and the syntax trees from tools/lean-check/es.js. The abstract syntax
 * of convert.js must give the same codes, otherwise the script fails (except for the families name-*,
 * value-* and duplicate-*, whose errors the reference reports while it parses). The script also checks the
 * hypotheses `DistinctItems` and `NotAtTopLevelTag` of the theorems on the abstract syntax of every static test.
 *
 *   node tools/lean-packages/14-element-directives-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { esGroups } from '../lean-check/es.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-14-element-directives-01';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/** @typedef {{ name: string, template: string, options: any, spec: string[], description: string, script?: string }} Case */
/** @type {Case[]} */
const cases = [];

const MODES = /** @type {const} */ ([
	['runes', { runes: true }, 'in runes mode'],
	['legacy', { runes: false }, 'in legacy mode']
]);
const KINDS = /** @type {const} */ (['use', 'class', 'style']);
/** The elements that are hosts of directives. @type {Array<[string, string, (item: string) => string]>} */
const ELEMENTS = [
	['element', 'a regular element', (item) => `<div ${item}></div>`],
	['svelte-element', 'svelte:element', (item) => `<svelte:element this={'div'} ${item}></svelte:element>`]
];
/** @type {Array<[string, string, (item: string) => string]>} */
const COMPONENTS = [
	['component', 'a component', (item) => `<Child ${item} />`],
	['component-member', 'a component named by a property', (item) => `<a.b ${item} />`],
	['svelte-component', 'svelte:component', (item) => `<svelte:component this={Child} ${item} />`],
	['svelte-self', 'svelte:self', (item) => `{#if c}<svelte:self ${item} />{/if}`]
];

// ---- names -------------------------------------------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const names = [
		['empty', '', 'an empty name'],
		['empty-modifier', '|important', 'an empty name and a modifier'],
		['empty-value', '={act}', 'an empty name and a value'],
		['name', 'act', 'a name'],
		['name-modifier', 'act|important', 'a name and a modifier']
	];
	for (const kind of KINDS)
		for (const [key, rest, what] of names)
			for (const [mode, options, where] of MODES)
				cases.push({ name: `name-${kind}-${key}-${mode}`, template: ELEMENTS[0][2](`${kind}:${rest}`), options, spec: [`${kind}.name.missing`], description: `A ${kind}: directive with ${what} ${where}` });
	for (const kind of KINDS) {
		cases.push({ name: `name-${kind}-empty-svelte-element`, template: ELEMENTS[1][2](`${kind}:`), options: {}, spec: [`${kind}.name.missing`], description: `A ${kind}: directive with an empty name on svelte:element` });
		cases.push({ name: `name-${kind}-empty-nested`, template: `{#each [a] as i}{#if i}<p><b ${kind}:></b></p>{/if}{/each}`, options: {}, spec: [`${kind}.name.missing`], description: `A ${kind}: directive with an empty name on an element inside blocks` });
	}
}

// ---- values ------------------------------------------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const values = [
		['none', '', 'no value'],
		['expression', '={a}', 'an expression'],
		['quoted-expression', '="{a}"', 'an expression in double quotes'],
		['single-quoted-expression', "='{a}'", 'an expression in single quotes'],
		['text', '=t', 'an unquoted text'],
		['quoted-text', '="t"', 'a quoted text'],
		['empty', '=""', 'an empty quoted value'],
		['slash', '=/', 'the value /'],
		['expressions', '={a}{b}', 'two unquoted expressions'],
		['quoted-expressions', '="{a}{b}"', 'two expressions in quotes'],
		['text-expression', '=t{a}', 'an unquoted text and an expression'],
		['quoted-text-expression', '="t{a}"', 'a text and an expression in quotes'],
		['quoted-space', '="{a} "', 'an expression and a space in quotes']
	];
	for (const kind of /** @type {const} */ (['use', 'class']))
		for (const [key, value, what] of values)
			for (const [mode, options, where] of MODES)
				cases.push({ name: `value-${kind}-${key}-${mode}`, template: ELEMENTS[0][2](`${kind}:act${value}`), options, spec: [`${kind}.value.invalid`], description: `A ${kind}: directive with ${what} ${where}` });
	for (const kind of /** @type {const} */ (['use', 'class']))
		for (const [key, value, what] of values.filter((v) => ['text', 'quoted-expressions', 'expression'].includes(v[0])))
			cases.push({ name: `value-${kind}-svelte-element-${key}`, template: ELEMENTS[1][2](`${kind}:act${value}`), options: {}, spec: [`${kind}.value.invalid`], description: `A ${kind}: directive with ${what} on svelte:element` });
}

// ---- hosts -------------------------------------------------------------------------------------
for (const kind of KINDS)
	for (const [key, item, what] of [
		['name', `${kind}:act`, 'without a value'],
		['value', `${kind}:act={a}`, 'with a value'],
		['sequence', `${kind}:act={a, b}`, 'with a sequence expression']
	])
		for (const [host, element, write] of [...COMPONENTS, ...ELEMENTS])
			for (const [mode, options, where] of MODES)
				cases.push({ name: `host-${kind}-${key}-${host}-${mode}`, template: write(item), options, spec: key === 'sequence' ? [`${kind}.component`, `${kind}.sequence`] : [`${kind}.component`], description: `A ${kind}: directive ${what} on ${element} ${where}` });

// ---- modifiers of style: -----------------------------------------------------------------------
for (const [key, mods] of [
	['none', ''],
	['important', '|important'],
	['twice', '|important|important'],
	['unknown', '|local'],
	['case', '|Important'],
	['empty', '|'],
	['important-empty', '|important|'],
	['empty-important', '||important'],
	['unknown-important', '|local|important']
])
	for (const [value, text] of [
		['shorthand', ''],
		['value', '={a}'],
		['text', '="red"']
	])
		for (const [mode, options, where] of MODES)
			cases.push({ name: `modifiers-${key}-${value}-${mode}`, template: ELEMENTS[value === 'text' ? 1 : 0][2](`style:color${mods}${text}`), options, spec: ['style.modifier.invalid'], description: `style:color${mods}${text} ${where}` });

// ---- duplicates --------------------------------------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const items = [
		['same', 'style:color={a} style:color={b}', 'two style: directives with the same name'],
		['shorthand', 'style:color style:color={b}', 'a shorthand and a style: directive with the same name'],
		['modifier', 'style:color={a} style:color|important={a}', 'two style: directives with the same name and different modifiers'],
		['shorthands', 'style:color|important style:color', 'two shorthand style: directives with the same name'],
		['apart', 'style:color={a} class:color style:top={b} style:color="red"', 'two style: directives with the same name and other items between them'],
		['case', 'style:color={a} style:COLOR={b}', 'two style: directives whose names differ in case'],
		['case-value', 'style:color="red" style:Color="red"', 'two style: directives with the same value whose names differ in case'],
		['different', 'style:color={a} style:top={a}', 'two style: directives with different names'],
		['attribute-before', 'style="color: red" style:color={a}', 'a style attribute before a style: directive for the same property'],
		['attribute-after', 'style:color={a} style="color: red"', 'a style attribute after a style: directive for the same property'],
		['attribute-name', 'style={a} style:style={b}', 'a style attribute and a style: directive named style'],
		['class', 'class:color style:color={a} color="c"', 'a class: directive, a style: directive and an attribute with one name'],
		['custom', 'style:--x={a} style:--X={b}', 'two custom properties whose names differ in case'],
		['custom-same', 'style:--x={a} style:--x={b}', 'two style: directives for the same custom property']
	];
	for (const [key, item, what] of items) {
		for (const [mode, options, where] of MODES) cases.push({ name: `duplicate-${key}-${mode}`, template: ELEMENTS[0][2](item), options, spec: ['style.duplicate'], description: `${what[0].toUpperCase()}${what.slice(1)} ${where}` });
		cases.push({ name: `duplicate-${key}-svelte-element`, template: ELEMENTS[1][2](item), options: {}, spec: ['style.duplicate'], description: `${what[0].toUpperCase()}${what.slice(1)} on svelte:element` });
	}
	cases.push({ name: 'duplicate-other-element', template: '<div style:color={a}><p style:color={b}></p></div>', options: {}, spec: ['style.duplicate'], description: 'style: directives with the same name on two elements' });
}

// ---- await -------------------------------------------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const expressions = [
		['await', 'await a', 'an await expression'],
		['argument', 'f(1, await a)', 'an await expression in an argument'],
		['object', '{ x: [await a] }', 'an await expression in an object literal'],
		['conditional', 'c ? await a : b', 'an await expression in a conditional expression'],
		['sequence', '(b, await a)', 'an await expression in a sequence expression'],
		['computed-key', '{ [await a]() {} }', 'an await expression in the key of a method'],
		['called', '(async () => await a)()', 'an await expression in an async arrow function that is called'],
		['arrow', 'async () => await a', 'an await expression in an async arrow function'],
		['arrow-body', 'async () => { await a; }', 'an await expression in the body of an async arrow function'],
		['function', 'async function () { await a; }', 'an await expression in an async function'],
		['method', '{ async m() { await a; } }', 'an await expression in an async method'],
		['nested', '() => async () => await a', 'an await expression in an arrow function inside another'],
		['both', '[async () => await a, await b]', 'await expressions inside and outside a function'],
		['none', 'a', 'no await expression']
	];
	/** @type {Array<[string, string, (e: string) => string, string]>} */
	const positions = [
		['use', 'the parameter of a use: directive', (e) => ELEMENTS[0][2](`use:act={${e}}`), 'use.await'],
		['use-quoted', 'the quoted parameter of a use: directive', (e) => ELEMENTS[0][2](`use:act="{${e}}"`), 'use.await'],
		['use-svelte-element', 'the parameter of a use: directive on svelte:element', (e) => ELEMENTS[1][2](`use:act={${e}}`), 'use.await'],
		['attach', 'an attach tag on a regular element', (e) => ELEMENTS[0][2](`{@attach ${e}}`), 'attach.await'],
		['attach-svelte-element', 'an attach tag on svelte:element', (e) => ELEMENTS[1][2](`{@attach ${e}}`), 'attach.await'],
		['attach-component', 'an attach tag on a component', (e) => COMPONENTS[0][2](`{@attach ${e}}`), 'attach.await'],
		['attach-svelte-component', 'an attach tag on svelte:component', (e) => COMPONENTS[2][2](`{@attach ${e}}`), 'attach.await'],
		['attach-svelte-self', 'an attach tag on svelte:self', (e) => COMPONENTS[3][2](`{@attach ${e}}`), 'attach.await']
	];
	for (const [position, place, write, id] of positions)
		for (const [key, expression, what] of expressions) {
			if (!['use', 'attach', 'attach-component'].includes(position) && !['await', 'argument', 'arrow', 'none'].includes(key)) continue;
			cases.push({ name: `await-${position}-${key}-async`, template: write(expression), options: { runes: true, experimental: { async: true } }, spec: [id], description: `${place[0].toUpperCase()}${place.slice(1)} with ${what}, with experimental.async` });
			if (['await', 'argument', 'arrow', 'method'].includes(key)) cases.push({ name: `await-${position}-${key}-sync`, template: write(expression), options: { runes: true }, spec: [id], description: `${place[0].toUpperCase()}${place.slice(1)} with ${what}, without experimental.async` });
		}
	cases.push({ name: 'await-class', template: ELEMENTS[0][2]('class:act={await a} style:color={await b}'), options: { runes: true, experimental: { async: true } }, spec: ['use.await'], description: 'Await expressions in class: and style: directives, where they are allowed, with experimental.async' });
}

// ---- sequence expressions in attach tags ---------------------------------------------------------
for (const [key, expression, what] of [
	['sequence', 'act, act', 'a sequence expression'],
	['three', 'a, b, act', 'a sequence expression of three operands'],
	['paren-operands', '(a), (act)', 'a sequence expression whose operands are parenthesized'],
	['paren', '(act, act)', 'a parenthesized sequence expression'],
	['paren-space', ' ( act, act ) ', 'a parenthesized sequence expression with white space around it'],
	['arguments', 'f(a, b)', 'a call with two arguments'],
	['arrow', '(x, y) => {}', 'an arrow function with two parameters']
])
	for (const [host, element, write] of [...COMPONENTS, ...ELEMENTS])
		for (const [mode, options, where] of MODES)
			cases.push({
				name: `attach-${key}-${host}-${mode}`,
				template: write(`{@attach ${expression}}`),
				options,
				spec: [host.endsWith('element') ? 'attach.element.sequence' : 'attach.component.sequence'],
				description: `An attach tag with ${what} on ${element} ${where}`
			});

// ---- names as references ------------------------------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const templates = [
		['none', '<p></p>', 'that nothing refers to'],
		['name', '<p use:act></p>', 'that an action names'],
		['member', '<p use:act.b.c></p>', 'whose property an action names'],
		['optional', '<p use:act?.b></p>', 'whose optional property an action names'],
		['second', '<p use:other.act></p>', 'with the name of the second part of the name of an action'],
		['nested', '{#if other}<div>{#each [1] as i}<b use:act={i}></b>{/each}</div>{/if}', 'that an action inside blocks and elements names'],
		['svelte-element', "<svelte:element this={'p'} use:act></svelte:element>", 'that an action of svelte:element names'],
		['each', '{#each [other] as act}<p use:act></p>{/each}', 'that the context of an each block shadows'],
		['each-pattern', '{#each [other] as { act }}<p use:act.b></p>{/each}', 'that a name of the pattern of an each block shadows'],
		['each-index', '{#each [other] as i, act}<p use:act></p>{/each}', 'that the index of an each block shadows'],
		['each-outside', '{#each [other] as act}<p use:act></p>{/each}<p use:act></p>', 'that an each block shadows, with an action after the block'],
		['each-else', '{#each [other] as act}<p></p>{:else}<p use:act></p>{/each}', 'that an action in the else branch of an each block with a context of the same name names'],
		['snippet', '{#snippet s(act)}<p use:act></p>{/snippet}{@render s(other)}', 'that a snippet parameter shadows'],
		['snippet-closure', '{#snippet s(i)}<p use:act={i}></p>{/snippet}{@render s(other)}', 'that an action in a snippet names'],
		['const', '{#if other}{@const act = other}<p use:act></p>{/if}', 'that a const tag shadows'],
		['const-sibling', '{#if other}{@const act = other}<p></p>{:else}<p use:act></p>{/if}', 'that an action in the branch after that of a const tag of the same name names']
		// not here: a `{:then}` or `{:catch}` value, and a const tag after the element. The reference
		// takes the name of an action as a reference before it declares these, so that it counts the
		// binding they shadow as referenced (a defect: `{act}` at the same place refers to them)
	];
	for (const [key, template, what] of templates) {
		cases.push({ name: `reference-${key}-legacy`, script: '\texport let act;\n\tconst other = () => {};', template, options: { runes: false }, spec: ['use.name.scope'], description: `A prop ${what} in legacy mode` });
		cases.push({ name: `reference-${key}-runes`, script: '\tlet act = () => {};\n\tconst other = () => {\n\t\tact = other;\n\t};', template, options: { runes: true }, spec: ['use.name.scope'], description: `A reassigned variable ${what} in runes mode` });
	}
}

/** @param {Case} c */
const source = (c) => c.script ? `<script>
${c.script}
</script>

${c.template}
` : `<script>
	import Child from './Child.svelte';
	let { a, b, c, color, top } = {};
	function f() {
		return act;
	}
	function act() {}
</script>

${c.template}
`;

/** Whether the reference may reject the case while it parses. @param {Case} c */
const parses = (c) => /^(name|value|duplicate)-/.test(c.name);

const CHILD = `<script>
	let props = $props();
</script>

<p {...props}></p>
`;

// ---- the runtime families -----------------------------------------------------------------------
/** @typedef {{ name: string, template: string, props: Array<[string, string]>, runes: boolean, spec: string[], description: string }} Run */
/** @type {Run[]} */
const runs = [];
{
	/** The bindings of the script: a value of the tiny language each, `{fn: 'l'}` a function. @type {Array<[string, string]>} */
	const props = [
		['t', "'one'"],
		['u', "'two'"],
		['z', '0'],
		['n', 'null'],
		['red', "'red'"],
		['blue', "'blue'"],
		['f', "{fn: 'f'}"],
		['g', "{fn: 'g'}"]
	];
	/** @type {Array<[string, string, string]>} */
	const forms = [
		['two', 'A, B', 'two operands'],
		['logged', 'ev(A), ev(B)', 'two operands whose evaluation is logged'],
		['three', 'ev(A), ev(B), ev(A)', 'three operands'],
		['literals', "ev('x, y'), [A, B], ev(B)", 'operands that contain commas'],
		['conditional', 'ev(A), t ? B : A', 'a conditional expression as its last operand']
	];
	/** @type {Array<{ key: string, spec: string, what: string, write: (e: string) => string, operands: Array<[string, string, string]> }>} */
	const items = [
		{ key: 'use', spec: 'use.sequence', what: 'the parameter of a use: directive', write: (e) => `use:f={${e}}`, operands: [['strings', 't', 'u'], ['null', 't', 'n']] },
		{ key: 'use-quoted', spec: 'use.sequence', what: 'the quoted parameter of a use: directive', write: (e) => `use:f="{${e}}"`, operands: [['strings', 't', 'u']] },
		{ key: 'attach', spec: 'attach.element.sequence', what: 'an attach tag', write: (e) => `{@attach ${e}}`, operands: [['functions', 'f', 'g'], ['falsy', 'f', 'n']] },
		{ key: 'class', spec: 'class.sequence', what: 'a class: directive', write: (e) => `class="k" class:on={${e}}`, operands: [['on', 'z', 't'], ['off', 't', 'z']] },
		{ key: 'class-quoted', spec: 'class.sequence', what: 'a quoted class: directive', write: (e) => `class:on="{${e}}"`, operands: [['on', 'z', 't']] },
		{ key: 'style', spec: 'style.sequence', what: 'a style: directive', write: (e) => `style="top: 1px" style:color={${e}}`, operands: [['value', 'red', 'blue'], ['null', 'red', 'n']] },
		{ key: 'style-quoted', spec: 'style.sequence', what: 'a quoted style: directive', write: (e) => `style:color|important="{${e}}"`, operands: [['value', 'red', 'blue']] }
	];
	for (const item of items)
		for (const [operands, a, b] of item.operands)
			for (const [form, text, what] of forms) {
				// the last operand of `three` is A: a function that is not called and a parenthesis-free text
				const expression = text.replace(/A/g, a).replace(/B/g, b);
				for (const [host, element, write] of [
					['element', 'a regular element', (/** @type {string} */ i) => `<div id="h" ${i}></div>`],
					['svelte-element', 'svelte:element', (/** @type {string} */ i) => `<svelte:element this={'div'} id="h" ${i}></svelte:element>`]
				]) {
					if (host === 'svelte-element' && form !== 'logged') continue;
					for (const runes of [true, false]) {
						if (!runes && form !== 'logged') continue;
						runs.push({
							name: `sequence-${item.key}-${operands}-${form}-${host}-${runes ? 'runes' : 'legacy'}`,
							template: /** @type {any} */ (write)(item.write(expression)),
							props,
							runes,
							spec: [item.spec],
							description: `The value of a sequence expression with ${what} in ${item.what} on ${element} ${runes ? 'in runes mode' : 'in legacy mode'}`
						});
					}
				}
			}
	// the values of class: and style: are not logged here: when they are evaluated, relative to the
	// attachment expressions, is implementation-defined (Annex E)
	runs.push({ name: 'sequence-all', template: '<div id="h" use:f={ev(t), ev(u)} class:on={z, t} {@attach ev(f), g} style:color={red, blue} use:g={u, t}></div>\n<p id="p" class:on={t, z} use:f={ev(u), t}></p>', props, runes: true, spec: ['use.sequence', 'attach.element.sequence', 'class.sequence', 'style.sequence'], description: 'Sequence expressions in the directives and attach tags of two elements' });

	// use.name.scope
	/** @type {Array<[string, string]>} */
	const outer = [
		['act', "{fn: 'outer'}"],
		['a', "{name: 'outer', b: {fn: 'b'}}"],
		['one', "{fn: 'one'}"],
		['two', "{fn: 'two'}"],
		['obj', "{name: 'obj', b: {fn: 'b'}}"],
		// without a name: the this value of an action whose name has no separator is implementation-defined
		['bare', "{act: {fn: 'act'}}"],
		['list', "[{name: 'x', b: {fn: 'b'}}, {name: 'y', b: {fn: 'b'}}]"],
		['holes', "[undefined, {name: 'y', b: {fn: 'b'}}, null]"]
	];
	/** @type {Array<[string, string, string]>} */
	const templates = [
		['script', '<p id="p" use:act use:a.b></p>', 'bindings of the script'],
		['each', '{#each [one, two] as act}<p id="p" use:act={1}></p>{/each}\n<p id="q" use:act></p>', 'the context of an each block'],
		['each-member', '{#each list as a}<p id="p" use:a.b></p>{/each}\n<p id="q" use:a.b></p>', 'the context of an each block as the object of a member'],
		['each-optional', '{#each holes as a}<p id="p" use:a?.b></p>{/each}\n<p id="q" use:a?.b></p>', 'the context of an each block as the object of an optional member'],
		['each-pattern', '{#each [bare] as { act }}<p id="p" use:act></p>{/each}', 'a name of the pattern of an each block'],
		['each-default', '{#each [bare, {act: two}] as { missing: act = one }}<p id="p" use:act></p>{/each}', 'a name with a default value of the pattern of an each block'],
		['each-key', '{#each [one, two] as act, i (i)}<p id="p" use:act={i}></p>{/each}', 'the context of a keyed each block'],
		['each-nested', '{#each [one] as act}{#each [two] as act}<p id="p" use:act></p>{/each}<p id="q" use:act></p>{/each}', 'the context of the inner of two each blocks'],
		['each-other', '{#each [one] as other}<p id="p" use:act use:other></p>{/each}', 'a binding of the script inside an each block that does not declare the name'],
		['snippet', '{#snippet s(act)}<p id="p" use:act={2}></p>{/snippet}\n{@render s(one)}{@render s(two)}\n<p id="q" use:act></p>', 'the parameter of a snippet'],
		['snippet-pattern', '{#snippet s({ act }, a)}<p id="p" use:act use:a.b></p>{/snippet}\n{@render s(bare, obj)}', 'the names of the parameters of a snippet'],
		['snippet-closure', '{#each [one] as act}{#snippet s(x)}<p id="p" use:act={x}></p>{/snippet}{@render s(1)}{/each}', 'the context of an each block around a snippet'],
		['snippet-each', '{#snippet s(act)}{#each [two] as act}<p id="p" use:act></p>{/each}<p id="q" use:act></p>{/snippet}{@render s(one)}', 'the context of an each block inside a snippet with a parameter of the same name'],
		['const-if', '{#if one}{@const act = two}<p id="p" use:act></p>{/if}\n<p id="q" use:act></p>', 'a const tag in an if block'],
		['const-each', '{#each list as x}{@const a = x}<p id="p" use:a.b></p>{/each}\n<p id="q" use:a.b></p>', 'a const tag in an each block'],
		['const-pattern', '{#each [bare] as x}{@const { act } = x}<p id="p" use:act></p>{/each}', 'a name of the pattern of a const tag'],
		['const-over-each', '{#each [one] as act}{#if act}{@const act = two}<p id="p" use:act></p>{/if}<p id="q" use:act></p>{/each}', 'a const tag inside an each block whose context has the same name'],
		['const-snippet', '{#snippet s(x)}{@const act = x}<p id="p" use:act></p>{/snippet}{@render s(one)}', 'a const tag in a snippet'],
		['const-nested-element', '{#if one}{@const act = two}<div id="d"><span id="s" use:act></span></div>{/if}', 'a const tag, on an element inside another element']
	];
	for (const [key, template, what] of templates)
		for (const runes of [true, false])
			runs.push({ name: `scope-${key}-${runes ? 'runes' : 'legacy'}`, template, props: outer, runes, spec: ['use.name.scope'], description: `An action named by ${what} ${runes ? 'in runes mode' : 'in legacy mode'}` });
}

/** @param {Run} r */
const runSource = (r) => `<script>
	const ev = (x) => (console.log(\`ev \${x}\`), x);
	const text = (x) => (x instanceof Element ? x.id : String(x));
	const fn = (label) =>
		Object.assign(
			function (...args) {
				console.log(\`\${this?.name ? this.name + '.' : ''}\${label}(\${args.map(text).join()})\`);
			},
			{ toString: () => label }
		);
${r.props.map(([n, t]) => `\tconst ${n} = ${t.replace(/\{fn: ('[^']*')\}/g, 'fn($1)')};`).join('\n')}
</script>

${r.template}
`;

// ---- the models --------------------------------------------------------------------------------
/** @param {string} command @param {any[]} xs */
const model = (command, xs) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));

/**
 * The inputs of `element-directives` for source texts. The oracles parse with the reference, which
 * rejects some of the early errors of this package while it parses; for a text with `parse` true
 * they read a text of the same length in which the directives are attributes with different names
 * (`use:act` is `use0act`), which has the same JavaScript at the same positions.
 * @param {Array<{ name: string, text: string, options: any, parse?: boolean }>} items
 */
async function inputsOf(items) {
	/** How many directives are before `at`, at most 9. @param {string} text @param {number} at */
	const digit = (text, at) => Math.min(9, [...text.slice(0, at).matchAll(/\b(use|class|style):/g)].length);
	const read = items.map((i) => (i.parse ? i.text.replace(/\b(use|class|style):/g, (_, kind, at) => kind + digit(i.text, at)) : i.text));
	const other = items.map((i, k) => ({ ...convert(read[k], i.options), es: esGroups(read[k]).map((/** @type {any} */ g) => ({ roots: g.roots, span: g.span })) }));
	const parsed = await runAst(
		items.map((i, k) => astItem(i.text, { fragments: other[k].syntax.fragments })),
		{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
	);
	const own = parsed.map((/** @type {any} */ p, /** @type {number} */ k) => {
		if (!p.ok) throw new Error(`${items[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
		return { ...parameterAnswers(other[k], p.component), component: p.component };
	});
	return { own, other };
}

/** The snippet blocks in a template, by position. @param {any} x @param {Map<number, any>} out */
function snippetBlocks(x, out = new Map()) {
	if (Array.isArray(x)) for (const y of x) snippetBlocks(y, out);
	else if (x && typeof x === 'object') {
		if (x.snippetBlock) out.set(x.snippetBlock.b.span.start, x.snippetBlock.b);
		for (const y of Object.values(x)) snippetBlocks(y, out);
	}
	return out;
}

/**
 * The answers of convert.js, also at the spans of the parameters of snippet blocks in the abstract
 * syntax of the model, which include the parentheses: without them the parameters have no names.
 * @param {any} input @param {any} component
 */
function parameterAnswers(input, component) {
	const theirs = snippetBlocks(input.component.fragment);
	const added = { fragments: /** @type {any[]} */ ([]), bound: /** @type {any[]} */ ([]) };
	for (const [at, b] of snippetBlocks(component.fragment)) {
		const { span } = b.parameters;
		const from = theirs.get(at).parameters.span;
		if (from.start === span.start && from.stop === span.stop) continue;
		const move = (/** @type {any[]} */ xs) => xs.filter((x) => x.kind === 'parameters' && x.span.start === from.start && x.span.stop === from.stop).map((x) => ({ ...x, span }));
		added.fragments.push(...move(input.syntax.fragments));
		added.bound.push(...move(input.static.bound));
	}
	return {
		...input,
		syntax: { ...input.syntax, fragments: [...input.syntax.fragments, ...added.fragments] },
		static: { ...input.static, bound: [...input.static.bound, ...added.bound] }
	};
}

/** The declarations that the names of the actions denote, for the output of `element-directives`. @param {any} r */
const denoted = (r) => JSON.stringify(r.actions.map((/** @type {any} */ a) => [a.name, a.binding]));

/** The spans of the items of all start tags in a template. @param {any} x @param {string[]} out */
function itemSpans(x, out = []) {
	if (Array.isArray(x)) for (const y of x) itemSpans(y, out);
	else if (x && typeof x === 'object') {
		if (Array.isArray(x.attributes))
			for (const i of x.attributes) {
				const [v] = /** @type {any[]} */ (Object.values(i));
				const { span } = v.span ? v : (v.a ?? v.d);
				out.push(`${span.start}-${span.stop}`);
			}
		for (const y of Object.values(x)) itemSpans(y, out);
	}
	return out;
}

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};

{
	const { own, other } = await inputsOf(cases.map((c) => ({ name: c.name, text: source(c), options: c.options, parse: parses(c) })));
	const outs = model('element-directives', own);
	const outsOther = model('element-directives', other);
	const plain = model('check', own);
	/** @param {any} r @returns {string[]} */
	const errorsOf = (r) => [...new Set(/** @type {string[]} */ (r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code)))];
	cases.forEach((c, k) => {
		const r = outs[k];
		for (const x of [r, outsOther[k], plain[k]]) if (x.error) throw new Error(`${c.name}: ${x.error}`);
		const { fragment, options, scripts, styles } = own[k].component;
		const spans = itemSpans([...fragment, ...options]);
		for (const s of [...scripts, ...styles]) for (const a of s.attributes) spans.push(`${a.span.start}-${a.span.stop}`);
		if ((!spans.length && !c.script) || new Set(spans).size !== spans.length) throw new Error(`${c.name}: no items, or two items with the same span (DistinctItems)`);
		const errors = errorsOf(r);
		// the abstract syntax of convert.js, and the answers of convert.js about await, agree
		for (const x of parses(c) ? [plain[k]] : [outsOther[k], plain[k]])
			if (errors.join() !== errorsOf(x).join() || r.mode !== x.mode) throw new Error(`${c.name}: ${JSON.stringify(x)} and ${JSON.stringify(r)}`);
		// so do the declarations that the names of actions denote
		if (!parses(c) && denoted(r) !== denoted(outsOther[k])) throw new Error(`${c.name}: actions ${denoted(r)} and ${denoted(outsOther[k])}`);
		// the specification does not order early errors
		if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
		stats[errors[0] ?? 'compile'] = (stats[errors[0] ?? 'compile'] ?? 0) + 1;
		const optionsLine = Object.keys(c.options).length ? `\tcompileOptions: ${JSON.stringify(c.options)}` : '';
		// a case with its own script lists its warnings, which are the subject of the test
		const warnings = r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'warning').map((/** @type {any} */ d) => d.code).sort();
		if (c.script && errors.length) throw new Error(`${c.name}: ${errors}`);
		const result = c.script
			? [`\tkind: '${warnings.length ? 'compile-warning' : 'compile'}'`, optionsLine, `\twarnings: ${JSON.stringify(warnings)}`]
			: errors.length ? [`\tkind: 'compile-error'`, optionsLine, `\terror: { code: '${errors[0]}' }`] : [`\tkind: 'compile'`, optionsLine];
		files.set(`${c.name}/main.svelte`, source(c));
		if (!c.script) files.set(`${c.name}/Child.svelte`, CHILD);
		files.set(`${c.name}/test.js`, testFile(c, `formal/lean/SvelteStatic, Annex D, \`element-directives\`; mode ${r.mode}`, result.filter(Boolean).join(',\n')));
	});
}

{
	const items = runs.map((r) => ({ name: r.name, text: runSource(r), options: { runes: r.runes } }));
	const { own, other } = await inputsOf(items);
	const statics = model('element-directives', own);
	const staticsOther = model('element-directives', other);
	const outs = model('directive-values', own.map((x, k) => ({ component: x.component, props: runs[k].props })));
	runs.forEach((r, k) => {
		const o = outs[k];
		if (statics[k].error || o.error) throw new Error(`${r.name}: ${JSON.stringify(statics[k].error ?? o.error)}`);
		const errors = statics[k].diagnostics.filter((/** @type {any} */ d) => d.severity === 'error');
		if (errors.length) throw new Error(`${r.name}: ${JSON.stringify(errors)}`);
		// every action has a reference, which denotes a declaration of its first part
		const names = [...r.template.matchAll(/use:([a-z]+)/g)].map((m) => m[1]);
		const cps = Array.from(items[k].text);
		if (statics[k].actions.map((/** @type {any} */ a) => a.name).sort().join() !== names.sort().join()) throw new Error(`${r.name}: actions ${JSON.stringify(statics[k].actions)}`);
		for (const a of statics[k].actions)
			if (!a.binding || cps.slice(a.binding.start, a.binding.stop).join('') !== a.name) throw new Error(`${r.name}: ${JSON.stringify(a)}`);
		if (denoted(statics[k]) !== denoted(staticsOther[k])) throw new Error(`${r.name}: actions ${denoted(statics[k])} and ${denoted(staticsOther[k])}`);
		stats.runtime = (stats.runtime ?? 0) + 1;
		const logs = [...o.hosts.flatMap((/** @type {any} */ h) => h.log), ...o.hosts.flatMap((/** @type {any} */ h) => h.calls)];
		// how many times the values of class: and style: are evaluated is implementation-defined
		// (Annex E): the log is one or more evaluations of all operands in order
		const repeated = r.spec.length === 1 && ['class.sequence', 'style.sequence'].includes(r.spec[0]) && logs.length > 0;
		const logCheck = repeated
			? `\t\tconst once = ${JSON.stringify(logs)};\n\t\tassert.ok(logs.length > 0);\n\t\tassert.deepEqual(logs, logs.map((_, i) => once[i % once.length]));\n\t\tassert.equal(logs.length % once.length, 0);`
			: `\t\tassert.deepEqual(logs, ${JSON.stringify(logs)});`;
		files.set(`${r.name}/main.svelte`, items[k].text);
		files.set(
			`${r.name}/test.js`,
			testFile(
				r,
				'formal/lean/SvelteRender, Annex D, `directive-values`',
				`\tkind: 'runtime',
	compileOptions: ${JSON.stringify(items[k].options)},
	test({ target, assert, logs }) {
		const words = (s, by) => s.split(by).map((x) => x.trim()).filter(Boolean).sort();
		const attributes = (el) =>
			[...el.attributes]
				.map(({ name, value }) => [name, name === 'class' ? words(value, ' ').join(' ') : name === 'style' ? words(value, ';').map((d) => d.replace(/\\s*([:!])\\s*/, '$1').replace(/\\s+!/, '!')).join(';') : value])
				.sort()
				.map(([name, value]) => \` \${name}="\${value}"\`)
				.join('');
		assert.deepEqual([...target.querySelectorAll('*')].map(attributes), ${JSON.stringify(o.hosts.map((/** @type {any} */ h) => h.attrs))});
${logCheck}
	}`
			)
		);
	});
}

/** @param {{ spec: string[], description: string }} c @param {string} from @param {string} body */
function testFile(c, from, body) {
	return (
		`// Generated by tools/lean-packages/14-element-directives-01.js from the Lean model\n` +
		`// (${from}). Do not edit: regenerate.\n` +
		`import { defineTest } from '#harness';\n\n` +
		`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
		`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n${body}\n});\n`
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
