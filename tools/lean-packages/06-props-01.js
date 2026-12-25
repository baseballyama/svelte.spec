#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-06-props-01) for the placement of the runes
 * of chapter 06 from the Lean model (formal/lean/SvelteStatic/Pkg06Props01.lean, `svelte-model
 * check-placement`, the functions `checkPlaced` and `checkModulePlaced` that the theorems of
 * Pkg06Props01Thm.lean are about):
 *
 * - props-*, props-id-*: `$props()` and `$props.id()` at the positions of a script (declarations of
 *   every kind, with other declarators, pattern targets and type annotations; statements without a
 *   block; blocks, functions, loops, classes; expressions), in the module script, in the template and
 *   in a Svelte module (props.early.placement, props.early.placement-unbraced, props.decl.kinds,
 *   props.id.early.placement, props.id.early.placement-unbraced);
 * - bindable-*: `$bindable()` (bindable.early.location);
 * - host-*: `$host()` in every place, with and without the `customElement` option and attribute
 *   (host.early.placement);
 * - trace-*: `$inspect.trace()` in functions of every kind, in every place, also in generator
 *   functions in production and in development mode (inspect.trace.early.placement,
 *   inspect.trace.early.generator).
 *
 * The input is that of `check-unified` (tools/lean-check/unified-run.js): the abstract syntax and the
 * syntax oracle of tools/lean-check/convert.js. The ECMAScript syntax trees come from es.js there,
 * with the nodes that it leaves out and that the package needs: the `export` declarations and the
 * type annotations of declarators. The expected outcome is what `check-placement` reports.
 *
 * The script fails if the placement codes that the unified check decides from the syntax oracle
 * (tools/lean-check/convert.js) are not those of the trees (except `customElement={null}` and a
 * declared `$props`, which `Ctx.placementCode` may not distinguish), if a tree is not well-formed
 * (`TreesWF`, the hypothesis
 * of the theorems for one call) or not `Shaped` (the hypothesis of the theorems about which calls are
 * rune calls), or if a case has two error codes.
 *
 *   node tools/lean-packages/06-props-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { parse as acornParse } from 'acorn';
import { convert } from '../lean-check/convert.js';
import { codesInput, optValue, warningCodes } from '../lean-check/codes.js';
import { cpMap, extInput, moduleInput } from '../lean-check/es.js';
import { sideTable, moduleSideTable } from '../lean-check/unified.js';
import { BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '06-props-01';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

const PROPS = 'props.early.placement';
const PROPS_UNBRACED = 'props.early.placement-unbraced';
const KINDS = 'props.decl.kinds';
const ID = 'props.id.early.placement';
const ID_UNBRACED = 'props.id.early.placement-unbraced';
const BINDABLE = 'bindable.early.location';
const HOST = 'host.early.placement';
const TRACE = 'inspect.trace.early.placement';
const GENERATOR = 'inspect.trace.early.generator';

/** @typedef {{ name: string, source: string, module?: boolean, options?: any, spec: string[], description: string, oracleDiffers?: boolean }} Case */
/** @type {Case[]} */
const cases = [];

/** @param {string} code @param {boolean} [ts] */
const script = (code, ts) => `<script${ts ? ' lang="ts"' : ''}>\n${indent(code)}\n</script>\n`;
/** @param {string} code */
const moduleScript = (code) => `<script module>\n${indent(code)}\n</script>\n`;
/** @param {string} code */
const indent = (code) => code.split('\n').map((l) => (l ? `\t${l}` : l)).join('\n');

/**
 * The positions of a call `R` in a script: key, code, description, and the requirements besides the
 * placement requirement.
 * @type {Array<[string, string, string, Array<'unbraced' | 'kinds'>?]>}
 */
const DECLARATIONS = [
	['let', 'let x = R;', 'the initializer of a let declaration', ['kinds']],
	['const', 'const x = R;', 'the initializer of a const declaration', ['kinds']],
	['var', 'var x = R;', 'the initializer of a var declaration', ['kinds']],
	['after-declarator', 'let a = 1, x = R;', 'the initializer of the second declarator of a declaration', ['kinds']],
	['before-declarator', 'const x = R, a = 1;', 'the initializer of the first of two declarators', ['kinds']],
	['between-declarators', 'var a, x = R, { b } = {};', 'the initializer of the second of three declarators', ['kinds']],
	['export-const', 'export const x = R;', 'the initializer of an exported const declaration', ['unbraced']],
	['export-var', 'export var x = R;', 'the initializer of an exported var declaration', ['unbraced', 'kinds']],
	['if', 'if (Math.random() < 2) var x = R;', 'a var declaration that is the body of an if statement', ['unbraced']],
	['else', 'if (Math.random() > 2) ;\nelse var x = R;', 'a var declaration that is the else branch of an if statement', ['unbraced']],
	['while', 'while (Math.random() > 2) var x = R;', 'a var declaration that is the body of a while statement', ['unbraced']],
	['do-while', 'do var x = R;\nwhile (Math.random() > 2);', 'a var declaration that is the body of a do-while statement', ['unbraced']],
	['label', 'l: var x = R;', 'a labelled var declaration', ['unbraced']],
	['nested-unbraced', 'l: if (Math.random() < 2) while (Math.random() > 2) var x = R;', 'a var declaration under a labelled statement, an if and a while without blocks', ['unbraced']],
	['else-if-label', 'if (Math.random() > 2) var a = 1;\nelse if (Math.random() < 2) l: m: var x = R;', 'a var declaration with two labels under an else and an if without blocks', ['unbraced']],
	['parenthesized', 'let x = (R);', 'the parenthesized initializer of a let declaration']
];
/** @type {Array<[string, string, string]>} */
const REJECTED = [
	['if-block', 'if (Math.random() < 2) {\n\tvar x = R;\n}', 'a var declaration in the block of an if statement'],
	['label-block', 'l: {\n\tlet x = R;\n}', 'a declaration in a labelled block'],
	['block', '{\n\tlet x = R;\n}', 'a declaration in a block'],
	['for-head', 'for (var x = R; ; ) {\n\tbreak;\n}', 'a declaration in the head of a for statement'],
	['for-body', 'for (; Math.random() > 2; ) var x = R;', 'a var declaration that is the body of a for statement'],
	['for-of-body', 'for (const a of []) var x = R;', 'a var declaration that is the body of a for-of statement'],
	['for-in-body', 'for (const a in {}) var x = R;', 'a var declaration that is the body of a for-in statement'],
	['switch-case', 'switch (1) {\n\tcase 1:\n\t\tvar x = R;\n}', 'a var declaration in a case of a switch statement'],
	['try', 'try {\n\tvar x = R;\n} catch {}', 'a declaration in a try block'],
	['catch', 'try {\n} catch (e) {\n\tvar x = R;\n}', 'a declaration in a catch clause'],
	['static-block', 'class C {\n\tstatic {\n\t\tvar x = R;\n\t}\n}', 'a declaration in a class static block'],
	['function', 'function f() {\n\tlet x = R;\n}', 'a declaration in a function'],
	['arrow', 'const f = () => {\n\tvar x = R;\n};', 'a declaration in an arrow function'],
	['method', 'class C {\n\tm() {\n\t\tlet x = R;\n\t}\n}', 'a declaration in a method'],
	['statement', 'R;', 'an expression statement'],
	['assignment', 'let x;\nx = R;', 'the right-hand side of an assignment'],
	['member', 'let x = R.a;', 'the object of a member expression'],
	['member-computed', "let x = R['a'];", 'the object of a computed member expression'],
	['argument', 'let x = String(R);', 'an argument of a call'],
	['array', 'let x = [R];', 'an element of an array literal'],
	['object', 'let x = { a: R };', 'a property value of an object literal'],
	['spread', 'let x = { ...R };', 'the argument of a spread element'],
	['conditional', 'let x = Math.random() < 2 ? R : 1;', 'an operand of a conditional expression'],
	['logical', 'let x = R ?? {};', 'an operand of a logical expression'],
	['template-literal', 'let x = `${R}`;', 'a substitution of a template literal'],
	['pattern-default', 'let { x = R } = {};', 'a default value of a pattern'],
	['computed-key', 'let { [R]: x } = {};', 'a computed key of a pattern'],
	['arrow-expression', 'const f = () => R;', 'the expression body of an arrow function'],
	['parameter-default', 'function f(a = R) {}', 'a default value of a parameter'],
	['class-field', 'class C {\n\tx = R;\n}', 'the value of a class field'],
	['superclass', 'class C extends R {}', 'the superclass of a class'],
	['if-test', 'if (R) ;', 'the test of an if statement'],
	['for-label', 'for (; Math.random() > 2; ) l: var x = R;', 'a labelled var declaration that is the body of a for statement'],
	['switch-discriminant', 'switch (R) {\n}', 'the discriminant of a switch statement'],
	['sequence', 'let x = (1, R);', 'an operand of a sequence expression'],
	['tagged-template', 'let x = R`a`;', 'the tag of a tagged template'],
	['optional-member', 'let x = R?.a;', 'the object of an optional member expression']
];
/** The places of the template: key, markup with `R`, description. @type {Array<[string, string, string]>} */
const TEMPLATE = [
	['expression', '{R}', 'an expression tag'],
	['attribute', '<p title={R}>a</p>', 'an attribute value'],
	['handler', '<button onclick={() => R}>a</button>', 'an arrow function in an attribute'],
	['if-test', '{#if R}a{/if}', 'the test of an if block'],
	['each', '{#each [R] as a}{a}{/each}', 'the expression of an each block'],
	['const-tag', '{#if true}{@const a = R}{a}{/if}', 'the initializer of a const tag'],
	['declaration-tag', '{let a = R}', 'the initializer of a declaration tag'],
	['snippet-parameter', '{#snippet s(a = R)}{a}{/snippet}', 'a default value of a snippet parameter'],
	['each-pattern', '{#each [{}] as { a = R }}{a}{/each}', 'a default value of the context pattern of an each block'],
	['then-pattern', '{#await {} then { a = R }}{a}{/await}', 'a default value of the pattern of a then clause'],
	['catch-pattern', '{#await {}}a{:catch { a = R }}{a}{/await}', 'a default value of the pattern of a catch clause'],
	['each-key', '{#each [1] as a (R)}{a}{/each}', 'the key of an each block'],
	['key-block', '{#key R}a{/key}', 'the expression of a key block'],
	['html-tag', '{@html R}', 'an html tag'],
	['attach-tag', '<p {@attach R}>a</p>', 'an attach tag'],
	['spread-attribute', '<p {...R}>a</p>', 'a spread attribute'],
	['quoted-attribute', '<p title="a{R}">a</p>', 'an expression in a quoted attribute value'],
	['class-directive', '<p class:a={R}>a</p>', 'a class directive'],
	['style-directive', '<p style:color={R}>a</p>', 'a style directive'],
	['await-expression', '{#await R}a{/await}', 'the expression of an await block'],
	['function-binding', '<input bind:value={() => R, () => {}} />', 'the getter of a function binding'],
	['element-this', '<svelte:element this={R}>a</svelte:element>', 'the this attribute of a dynamic element'],
	['snippet-argument', '{#snippet s(a)}{a}{/snippet}{@render s(R)}', 'an argument of a render tag'],
	['function-body', '<button onclick={() => { let a = R; }}>a</button>', 'the initializer of a declaration of a function in an attribute']
];

// ---- $props() and $props.id() ------------------------------------------------------------------
for (const [key, call, own, unbraced, name] of /** @type {const} */ ([
	['props', '$props()', PROPS, PROPS_UNBRACED, 'p'],
	['props-id', '$props.id()', ID, ID_UNBRACED, 'id']
])) {
	const write = (/** @type {string} */ code) => code.replaceAll('R', call).replace(/\bx\b/g, name);
	/** @param {string[]} [extra] */
	const specs = (extra = []) => [
		own,
		...extra.flatMap((e) => (e === 'unbraced' ? [unbraced] : key === 'props' ? [KINDS] : []))
	];
	for (const [k, code, what, extra] of DECLARATIONS)
		cases.push({ name: `${key}-${k}`, source: script(write(code)), spec: specs(extra), description: `${call} as ${what} in the instance script` });
	for (const [k, code, what] of REJECTED)
		cases.push({ name: `${key}-${k}`, source: script(write(code)), spec: [own], description: `${call} as ${what} in the instance script` });
	for (const [k, code, what] of DECLARATIONS.filter((d) => ['let', 'export-const', 'if'].includes(d[0]))) {
		cases.push({ name: `${key}-module-script-${k}`, source: moduleScript(write(code)), spec: [own], description: `${call} as ${what} in the module script` });
		cases.push({ name: `${key}-svelte-module-${k}`, module: true, source: write(code) + '\n', spec: [own], description: `${call} as ${what} in a Svelte module` });
	}
	for (const [k, code, what] of REJECTED.filter((d) => ['function', 'statement'].includes(d[0])))
		cases.push({ name: `${key}-svelte-module-${k}`, module: true, source: write(code) + '\n', spec: [own], description: `${call} as ${what} in a Svelte module` });
	for (const [k, markup, what] of TEMPLATE)
		cases.push({ name: `${key}-template-${k}`, source: script('let q = $state(1);') + '\n' + markup.replaceAll('R', call) + '\n', options: { runes: true }, spec: [own], description: `${call} in ${what}` });
	cases.push({
		name: `${key}-optional-call`,
		source: script(`let ${name} = ${call.replace(/\(\)$/, '?.()')};`),
		spec: [own],
		description: `The optional call ${call.replace(/\(\)$/, '?.()')} as the initializer of a let declaration, whose parent is the optional chain`
	});
	// the targets
	cases.push({
		name: `${key}-object-pattern`,
		source: script(`let { a, ...rest } = ${call};`),
		spec: [own],
		description: `${call} as the initializer of a declarator with an object pattern`
	});
	// TypeScript
	/** @type {Array<[string, string, string]>} */
	const ts = [
		['annotation', 'let x: T = R;', 'a declaration with a type annotation'],
		['annotation-const', 'const a: number = 1, x: T = R;', 'the second declarator of a const declaration with type annotations'],
		['annotation-unbraced', 'if (Math.random() < 2) var x: T = R;', 'a var declaration with a type annotation that is the body of an if statement'],
		['as', 'let x = R as T;', 'an initializer with a type assertion'],
		['satisfies', 'const x = R satisfies T;', 'an initializer with a satisfies operator'],
		['non-null', 'var x = R!;', 'an initializer with a non-null assertion'],
		['annotation-function', 'function f() {\n\tlet x: T = R;\n}', 'a declaration with a type annotation in a function']
	];
	for (const [k, code, what] of ts) {
		const type = key === 'props' ? 'interface T {\n\ta?: number;\n}\n' : 'type T = string;\n';
		cases.push({
			name: `${key}-ts-${k}`,
			source: script(type + write(code), true),
			spec: k === 'annotation-unbraced' ? specs(['unbraced', 'kinds']) : k === 'annotation-function' ? [own] : specs(['kinds']),
			description: `${call} as the initializer of ${what} in a TypeScript component`
		});
	}
}
cases.push({
	name: 'props-ts-annotation-pattern',
	source: script('let { a, b = 2 }: { a: number; b?: number } = $props();', true),
	spec: [PROPS, KINDS],
	description: '$props() as the initializer of a declaration with an annotated object pattern in a TypeScript component'
});
cases.push({
	name: 'props-pattern-var-declarators',
	source: script('var q = 1, { a, b: c = 2, ...rest } = $props(), r = 3;'),
	spec: [PROPS, KINDS],
	description: '$props() as the initializer of an object pattern between two other declarators of a var declaration'
});
cases.push({
	name: 'props-id-array-pattern',
	source: script('let [a] = $props.id();'),
	spec: [ID],
	description: '$props.id() as the initializer of a declarator with an array pattern'
});
cases.push({
	name: 'props-template-each-pattern-key',
	source: '{#each [{}] as { [$props()]: a }}{a}{/each}\n',
	options: { runes: true },
	spec: [PROPS],
	description: '$props() in a computed key of the context pattern of an each block'
});
cases.push({
	name: 'props-parameter-named-props',
	source: script('function f($props) {\n\treturn $props();\n}'),
	options: { runes: true },
	spec: [PROPS, 'state.rune.shadowed'],
	description: 'A call of a parameter named $props in the instance script, which is not a rune call'
});
cases.push({
	name: 'props-svelte-module-parameter',
	module: true,
	source: 'export function f($props) {\n\treturn $props();\n}\n',
	spec: [PROPS, 'state.rune.shadowed'],
	description: 'A call of a parameter named $props in a Svelte module, which is not a rune call'
});

// ---- $bindable() -------------------------------------------------------------------------------
{
	/** Script positions. @type {Array<[string, string, string]>} */
	const scripts = [
		['shorthand', 'let { a = $bindable() } = $props();', 'the default value of a shorthand property of a props declaration'],
		['fallback', 'let { a = $bindable(1), b } = $props();', 'the default value, with a fallback, of a property of a props declaration'],
		['renamed', 'let { a: b = $bindable() } = $props();', 'the default value of a renamed property of a props declaration'],
		['string-key', "let { 'a-b': b = $bindable(), ...rest } = $props();", 'the default value of a property with a string key of a props declaration'],
		['declarators', 'var q = 1, { a = $bindable() } = $props(), r = 2;', 'the default value of a property of a props declaration between other declarators'],
		['unbraced', 'l: if (Math.random() < 2) var { a = $bindable() } = $props();', 'the default value of a property of a props declaration without a block'],
		['exported', 'export const { a = $bindable() } = $props();', 'the default value of a property of an exported props declaration'],
		['two', 'let { a = $bindable(), b = $bindable(2) } = $props();', 'the default values of two properties of a props declaration'],
		['nullish', 'let { a = $bindable() ?? 1 } = $props();', 'an operand of the default value of a property of a props declaration'],
		['array-in-fallback', 'let { a = [$bindable()] } = $props();', 'an element of an array that is the default value of a property of a props declaration'],
		['member', 'let { a = $bindable().b } = $props();', 'the object of a member expression in a default value'],
		['argument', 'let { a = $bindable($bindable()) } = $props();', 'the argument of another $bindable call'],
		['arrow', 'let { a = () => $bindable() } = $props();', 'the body of an arrow function in a default value'],
		['other-pattern', 'let { a = $bindable() } = {};', 'the default value of a property of a pattern initialized by an object literal'],
		['props-id-pattern', 'let { a = $bindable() } = String($props);'.replace('String($props)', 'Object({})'), 'the default value of a property of a pattern initialized by a call that is not $props()'],
		['props-member', 'const p = $props();\nlet { a = $bindable() } = p;', 'the default value of a property of a pattern initialized by the props object'],
		['array-pattern', 'let [a = $bindable()] = [];', 'the default value of an element of an array pattern'],
		['parameter', 'function f(a = $bindable()) {}', 'the default value of a parameter'],
		['parameter-pattern', 'function f({ a = $bindable() }) {}', 'the default value of a property of a parameter pattern'],
		['assignment-pattern', 'let a;\n({ a = $bindable() } = {});', 'the default value of a property of an assignment pattern'],
		['for-of', 'for (const { a = $bindable() } of []) ;', 'the default value of a property of the pattern of a for-of statement'],
		['variable', 'let a = $bindable();', 'the initializer of a declaration'],
		['computed-key', 'let { [$bindable()]: a } = {};', 'a computed key of a pattern'],
		['statement', '$bindable();', 'an expression statement'],
		['assigned', 'let a;\na = $bindable();', 'the right-hand side of an assignment'],
		['parenthesized', 'let { a = ($bindable()) } = ($props());', 'the parenthesized default value of a property of a props declaration'],
		['number-key', 'let { 0: a = $bindable() } = $props();', 'the default value of a property with a number key of a props declaration'],
		['optional-call', 'let { a = $bindable?.() } = $props();', 'an optional call that is the default value of a property of a props declaration'],
		['conditional', 'let { a = 1 ? $bindable() : 2 } = $props();', 'an operand of a conditional expression that is the default value of a property of a props declaration'],
		['sequence', 'let { a = (1, $bindable()) } = $props();', 'an operand of a sequence expression that is the default value of a property of a props declaration'],
		['state-pattern', 'let { a = $bindable() } = $state({});', 'the default value of a property of a pattern initialized by $state()'],
		['shadowed-props', 'function f($props) {\n\tlet { a = $bindable() } = $props();\n}', 'the default value of a property of a pattern initialized by a call of a parameter named $props'],
		['second-pattern', 'let { a = $bindable() } = $props(), { b = $bindable() } = {};', 'the default value of a property of a pattern initialized by an object literal, after a props declaration']
	];
	for (const [k, code, what] of scripts)
		cases.push({ name: `bindable-${k}`, source: script(code), spec: k === 'declarators' ? [BINDABLE, KINDS] : k === 'unbraced' || k === 'exported' ? [BINDABLE, PROPS_UNBRACED] : [BINDABLE], description: `$bindable() as ${what} in the instance script`, oracleDiffers: k === 'shadowed-props' });
	cases.push({
		name: 'bindable-ts-annotation',
		source: script('let { a = $bindable() }: { a?: number } = $props();', true),
		spec: [BINDABLE, KINDS],
		description: '$bindable() as the default value of a property of an annotated props declaration in a TypeScript component'
	});
	cases.push({
		name: 'bindable-ts-as',
		source: script('let { a = $bindable(1) as number } = $props() as { a: number };', true),
		spec: [BINDABLE],
		description: '$bindable() with a type assertion as the default value of a property of a props declaration in a TypeScript component'
	});
	for (const [k, code, what] of scripts.filter((s) => ['other-pattern', 'variable', 'statement'].includes(s[0]))) {
		cases.push({ name: `bindable-module-script-${k}`, source: moduleScript(code), spec: [BINDABLE], description: `$bindable() as ${what} in the module script` });
		cases.push({ name: `bindable-svelte-module-${k}`, module: true, source: code + '\n', spec: [BINDABLE], description: `$bindable() as ${what} in a Svelte module` });
	}
	cases.push({
		name: 'bindable-svelte-module-props',
		module: true,
		source: 'let { a = $bindable() } = $props();\n',
		spec: [BINDABLE, PROPS],
		description: '$bindable() in the pattern of a $props() declaration in a Svelte module, where $props() is rejected'
	});
	/** @type {Array<[string, string, string]>} */
	const template = [
		...TEMPLATE,
		['snippet-pattern', '{#snippet s({ a = R })}{a}{/snippet}', 'the default value of a property of a snippet parameter pattern'],
		['const-tag-pattern', '{#if true}{@const { a = R } = {}}{a}{/if}', 'the default value of the pattern of a const tag']
	];
	for (const [k, markup, what] of template)
		cases.push({ name: `bindable-template-${k}`, source: markup.replaceAll('R', '$bindable()') + '\n', options: { runes: true }, spec: [BINDABLE], description: `$bindable() in ${what}` });
}

// ---- $host() -----------------------------------------------------------------------------------
{
	/** @type {Array<[string, string, any, string, boolean?]>} */
	const configs = [
		['none', '', undefined, 'without a customElement option or attribute'],
		['option', '', { customElement: true }, 'with the customElement option'],
		['option-false', '', { customElement: false }, 'with the customElement option false'],
		['tag', '<svelte:options customElement="x-pkg-06-props-01" />\n\n', undefined, 'with a customElement attribute that is a tag name'],
		['tag-option-false', '<svelte:options customElement="x-pkg-06-props-01" />\n\n', { customElement: false }, 'with a customElement attribute and the customElement option false'],
		['object', "<svelte:options customElement={{ shadow: 'none' }} />\n\n", undefined, 'with a customElement attribute that is an object'],
		['null', '<svelte:options customElement={null} />\n\n', undefined, 'with the attribute customElement={null}', true],
		['empty-tag', '<svelte:options customElement="" />\n\n', undefined, 'with an empty customElement attribute'],
		['quoted-null', '<svelte:options customElement="{null}" />\n\n', undefined, 'with the attribute customElement="{null}"', true],
		['null-option', '<svelte:options customElement={null} />\n\n', { customElement: true }, 'with the attribute customElement={null} and the customElement option']
	];
	/** @type {Array<[string, string, string]>} */
	const places = [
		['instance', script('const h = $host();'), 'a declaration of the instance script'],
		['function', script('function f() {\n\t{\n\t\treturn [$host()];\n\t}\n}'), 'a nested block of a function of the instance script'],
		['template', '<p>{typeof $host()}</p>\n', 'a template expression'],
		['handler', '<button onclick={() => $host().focus()}>a</button>\n', 'an arrow function of the template'],
		['module-script', moduleScript('export function f() {\n\treturn $host();\n}'), 'the module script']
	];
	for (const [ck, element, options, config, oracleDiffers] of configs)
		for (const [pk, source, what] of places) {
			if (!['none', 'option', 'tag'].includes(ck) && !['instance', 'template', 'module-script'].includes(pk)) continue;
			cases.push({ name: `host-${pk}-${ck}`, source: element + source, options, spec: [HOST], description: `$host() in ${what} of a component ${config}`, oracleDiffers: oracleDiffers && pk !== 'module-script' });
		}
	for (const [k, code, what] of [
		['statement', '$host();', 'an expression statement'],
		['member', 'const a = $host().title;', 'the object of a member expression'],
		['if-block', 'if (Math.random() < 2) {\n\tconst a = { h: $host() };\n}', 'a property value in a block'],
		['class', 'class C {\n\th = $host();\n}', 'the value of a class field'],
		['parameter', 'function f(a = $host()) {}', 'the default value of a parameter'],
		['generator', 'function* f() {\n\tyield $host();\n}', 'the operand of yield in a generator'],
		['optional-call', 'const a = $host?.();', 'an optional call']
	])
		cases.push({ name: `host-anywhere-${k}`, source: script(code), options: { customElement: true }, spec: [HOST], description: `$host() as ${what} in the instance script of a component with the customElement option` });
	cases.push({ name: 'host-each-pattern-none', source: '{#each [{}] as { a = $host() }}{typeof a}{/each}\n', options: { runes: true }, spec: [HOST], description: '$host() in a default value of the context pattern of an each block of a component without a customElement option or attribute' });
	cases.push({ name: 'host-svelte-module', module: true, source: 'export const h = $host();\n', spec: [HOST], description: '$host() in a declaration of a Svelte module' });
	cases.push({ name: 'host-svelte-module-function', module: true, source: 'export function f() {\n\treturn $host();\n}\n', spec: [HOST], description: '$host() in a function of a Svelte module' });
}

// ---- $inspect.trace() --------------------------------------------------------------------------
{
	const T = '$inspect.trace()';
	/** Functions whose body starts with the call. @type {Array<[string, string, string, boolean?]>} */
	const first = [
		['declaration', 'function f() {\n\tT;\n}', 'a function declaration'],
		['declaration-rest', "function f(a, b = 1) {\n\tT;\n\treturn a + b;\n}", 'a function declaration with parameters and other statements'],
		['expression', 'const f = function () {\n\tT;\n};', 'a function expression'],
		['named-expression', 'const f = function g() {\n\tT;\n};', 'a named function expression'],
		['arrow', 'const f = () => {\n\tT;\n};', 'an arrow function with a block body'],
		['async', 'async function f() {\n\tT;\n}', 'an async function'],
		['async-arrow', 'const f = async () => {\n\tT;\n};', 'an async arrow function'],
		['method', 'class C {\n\tm() {\n\t\tT;\n\t}\n}', 'a method of a class'],
		['constructor', 'class C {\n\tconstructor() {\n\t\tT;\n\t}\n}', 'a constructor'],
		['getter', 'class C {\n\tget a() {\n\t\tT;\n\t\treturn 1;\n\t}\n}', 'a getter'],
		['object-method', 'const o = {\n\tm() {\n\t\tT;\n\t}\n};', 'a method of an object literal'],
		['nested', 'function f() {\n\treturn [1].map((x) => {\n\t\tT;\n\t\treturn x;\n\t});\n}', 'an arrow function in a function'],
		['label', "const f = () => {\n\t$inspect.trace('label');\n};", 'an arrow function, with a label'],
		['generator', 'function* f() {\n\tT;\n}', 'a generator declaration', true],
		['generator-expression', 'const f = function* () {\n\tT;\n\tyield 1;\n};', 'a generator expression', true],
		['generator-method', 'class C {\n\t*m() {\n\t\tT;\n\t}\n}', 'a generator method of a class', true],
		['generator-object-method', 'const o = {\n\t*m() {\n\t\tT;\n\t}\n};', 'a generator method of an object literal', true],
		['generator-async', 'async function* f() {\n\tT;\n}', 'an async generator', true],
		['setter', 'const o = {\n\tset a(v) {\n\t\tT;\n\t}\n};', 'a setter'],
		['static-method', 'class C {\n\tstatic m() {\n\t\tT;\n\t}\n}', 'a static method of a class'],
		['private-method', 'class C {\n\t#m() {\n\t\tT;\n\t}\n}', 'a private method of a class'],
		['class-field', 'class C {\n\ta = () => {\n\t\tT;\n\t};\n}', 'an arrow function that is the value of a class field'],
		['parenthesized', 'function f() {\n\t(T);\n}', 'a function declaration, in parentheses,'],
		['in-generator-parameter', 'function* f(a = () => {\n\tT;\n}) {}', 'an arrow function in a parameter of a generator'],
		['exported', 'export function f() {\n\tT;\n}', 'an exported function declaration'],
		['generator-private', 'class C {\n\tstatic *#m() {\n\t\tT;\n\t}\n}', 'a private static generator method of a class', true],
		['generator-computed', "const o = {\n\t*['a']() {\n\t\tT;\n\t}\n};", 'a generator method with a computed key', true],
		['generator-exported', 'export function* f() {\n\tT;\n}', 'an exported generator declaration', true],
		['generator-returned', 'function f() {\n\treturn function* () {\n\t\tT;\n\t};\n}', 'a generator expression in a function', true],
		['generator-inner', 'function* f() {\n\tyield () => {\n\t\tT;\n\t};\n}', 'an arrow function in a generator']
	];
	/** @type {Array<[string, string, string]>} */
	const other = [
		['top', 'T;', 'an expression statement at the top level'],
		['initializer', 'const t = T;', 'the initializer of a declaration'],
		['second', 'function f() {\n\tlet a = 1;\n\tT;\n}', 'the second statement of a function body'],
		['use-strict', "function f() {\n\t'use strict';\n\tT;\n}", "a statement after the directive 'use strict'"],
		['directive', "function f() {\n\t'use foo';\n\tT;\n}", 'a statement after a directive that ECMA-262 does not define'],
		['again', 'function f() {\n\tT;\n\tT;\n}', 'the first and the second statement of a function body'],
		['await', 'async function f() {\n\tawait T;\n}', 'the operand of await'],
		['switch', 'function f() {\n\tswitch (1) {\n\t\tdefault:\n\t\t\tT;\n\t}\n}', 'a statement of a case of a switch statement'],
		['method-static-block', 'class C {\n\tm() {\n\t\tclass D {\n\t\t\tstatic {\n\t\t\t\tT;\n\t\t\t}\n\t\t}\n\t}\n}', 'the first statement of a class static block in a method'],
		['empty', 'function f() {\n\t;\n\tT;\n}', 'a statement after an empty statement'],
		['block', 'function f() {\n\t{\n\t\tT;\n\t}\n}', 'the first statement of a block that is the first statement of a function'],
		['if', 'function f() {\n\tif (true) T;\n}', 'the body of an if statement of a function'],
		['label-statement', 'function f() {\n\tl: T;\n}', 'a labelled statement of a function'],
		['return', 'function f() {\n\treturn T;\n}', 'the argument of a return statement'],
		['void', 'function f() {\n\tvoid T;\n}', 'the operand of void'],
		['sequence', 'function f() {\n\tT, 1;\n}', 'an operand of a sequence expression'],
		['member', 'function f() {\n\tT.a;\n}', 'the object of a member expression'],
		['arrow-expression', 'const f = () => T;', 'the expression body of an arrow function'],
		['parameter', 'function f(a = T) {}', 'the default value of a parameter'],
		['static-block', 'class C {\n\tstatic {\n\t\tT;\n\t}\n}', 'the first statement of a class static block'],
		['generator-second', 'function* f() {\n\tyield 1;\n\tT;\n}', 'the second statement of a generator'],
		['generator-block', 'function* f() {\n\t{\n\t\tT;\n\t}\n}', 'a statement of a block of a generator']
	];
	const own = (/** @type {boolean | undefined} */ gen) => (gen ? [GENERATOR, TRACE] : [TRACE]);
	const put = (/** @type {string} */ code) => code.replace(/\bT\b/g, T);
	for (const [k, code, what, gen] of first) {
		const d = `$inspect.trace() as the first statement of ${what}`;
		cases.push({ name: `trace-instance-${k}`, source: script(put(code)), spec: own(gen), description: `${d} in the instance script` });
		if (gen || k === 'generator-inner')
			cases.push({ name: `trace-instance-${k}-dev`, source: script(put(code)), options: { dev: true }, spec: [GENERATOR, TRACE], description: `${d} in the instance script, in development mode` });
		if (['declaration', 'arrow', 'method', 'async', 'generator', 'generator-method'].includes(k)) {
			cases.push({ name: `trace-module-script-${k}`, source: moduleScript(put(code)), spec: own(gen), description: `${d} in the module script` });
			cases.push({ name: `trace-svelte-module-${k}`, module: true, source: put(code) + '\n', spec: own(gen), description: `${d} in a Svelte module` });
		}
	}
	cases.push({ name: 'trace-svelte-module-generator-dev', module: true, source: put('function* f() {\n\tT;\n}\n'), options: { dev: true }, spec: [GENERATOR], description: '$inspect.trace() as the first statement of a generator declaration in a Svelte module, in development mode' });
	for (const [k, code, what] of other) {
		cases.push({ name: `trace-instance-${k}`, source: script(put(code)), spec: k.startsWith('generator') ? [TRACE, GENERATOR] : [TRACE], description: `$inspect.trace() as ${what} in the instance script` });
		if (['top', 'second', 'use-strict', 'arrow-expression'].includes(k)) {
			cases.push({ name: `trace-module-script-${k}`, source: moduleScript(put(code)), spec: [TRACE], description: `$inspect.trace() as ${what} in the module script` });
			cases.push({ name: `trace-svelte-module-${k}`, module: true, source: put(code) + '\n', spec: [TRACE], description: `$inspect.trace() as ${what} in a Svelte module` });
		}
	}
	for (const [k, markup, what, spec] of /** @type {Array<[string, string, string, string[]]>} */ ([
		['handler', '<button onclick={() => { T; }}>a</button>', 'the first statement of an arrow function in an attribute', [TRACE]],
		['handler-second', '<button onclick={() => { let a = 1; T; }}>a</button>', 'the second statement of an arrow function in an attribute', [TRACE]],
		['handler-expression', '<button onclick={() => T}>a</button>', 'the expression body of an arrow function in an attribute', [TRACE]],
		['function', '{(function () { T; return 1; })()}', 'the first statement of a function expression in an expression tag', [TRACE]],
		['generator', '{[...(function* () { T; yield 1; })()]}', 'the first statement of a generator expression in an expression tag', [GENERATOR, TRACE]],
		['expression', '{T}', 'the expression of an expression tag', [TRACE]],
		['const-tag', '{#if true}{@const f = () => { T; }}{f()}{/if}', 'the first statement of an arrow function in a const tag', [TRACE]],
		['each-pattern', '{#each [{}] as { a = T }}{a}{/each}', 'a default value of the context pattern of an each block', [TRACE]],
		['attach', '<p {@attach () => { T; }}>a</p>', 'the first statement of an arrow function in an attach tag', [TRACE]]
	]))
		cases.push({ name: `trace-template-${k}`, source: put(markup) + '\n', options: { runes: true }, spec, description: `$inspect.trace() as ${what}` });
}

// ---- the trees ---------------------------------------------------------------------------------
/**
 * The nodes that es.js leaves out: `ExportNamedDeclaration` around an exported declaration that is a
 * statement of `roots`, and the type annotations of declarators.
 * @param {any[]} body the statements of the program (ESTree) @param {any[]} roots @param {Int32Array} cp
 */
function complete(body, roots, cp) {
	const at = (/** @type {any} */ n) => ({ start: cp[n.start], stop: cp[n.end] });
	/** @type {Map<string, any>} */
	const annotations = new Map();
	(function walk(/** @type {any} */ n) {
		if (Array.isArray(n)) return n.forEach(walk);
		if (!n || typeof n !== 'object') return;
		if (n.type === 'VariableDeclarator' && n.id.typeAnnotation) {
			const { start, stop } = at(n);
			annotations.set(`${start}:${stop}`, n.id.typeAnnotation);
		}
		for (const [k, v] of Object.entries(n)) if (!['loc', 'metadata', 'parent'].includes(k)) walk(v);
	})(body);
	(function walk(/** @type {any} */ n) {
		if (Array.isArray(n)) return n.forEach(walk);
		if (!n || typeof n !== 'object') return;
		if (n.declarator) {
			const d = n.declarator;
			const ann = annotations.get(`${d.sp.start}:${d.sp.stop}`);
			if (ann) d.target = { node: { type: 'TSTypeAnnotation', kids: [d.target, { leaf: { type: ann.typeAnnotation.type, sp: at(ann.typeAnnotation) } }], sp: at(ann) } };
			walk(d.init);
		} else Object.values(n).forEach(walk);
	})(roots);
	return roots.map((r, i) =>
		body[i].type === 'ExportNamedDeclaration' && body[i].declaration ? { node: { type: 'ExportNamedDeclaration', kids: [r], sp: at(body[i]) } } : r
	);
}

const FILENAME = 'main.svelte';
const warnings = warningCodes(ROOT);
const components = cases.filter((c) => !c.module);
const converted = components.map((c) => convert(c.source, c.options ?? {}));
/** @type {Map<Case, any>} */
const inputs = new Map();
components.forEach((c, k) => {
	const x = extInput(codesInput(converted[k], c.source, c.options ?? {}, { filename: FILENAME, warnings }), c.source);
	const ast = parse(c.source, { modern: true });
	const cp = cpMap(c.source);
	for (const g of x.es) {
		const program = g.place === 'moduleScript' ? ast.module : g.place === 'instanceScript' ? ast.instance : null;
		if (program) g.roots = complete(/** @type {any} */ (program).content.body, g.roots, cp);
	}
	inputs.set(c, { ...x, side: sideTable(c.source) });
});
for (const c of cases.filter((c) => c.module)) {
	const m = await moduleInput(c.source);
	const { body } = acornParse(c.source, { ecmaVersion: 'latest', sourceType: 'module' });
	inputs.set(c, {
		...m,
		roots: complete(body, m.roots, cpMap(c.source)),
		side: await moduleSideTable(c.source),
		compileOptions: optValue({ filename: 'main.svelte.js', generate: 'client', dev: !!c.options?.dev }, 'main.svelte.js'),
		filtered: []
	});
}

// ---- the model ---------------------------------------------------------------------------------
const outs = JSON.parse(
	execFileSync(BIN, ['check-placement'], { input: JSON.stringify(cases.map((c) => inputs.get(c))), encoding: 'utf8', maxBuffer: 1 << 29 })
);

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
const PLACEMENT = new Set(['props_invalid_placement', 'props_id_invalid_placement', 'bindable_invalid_location', 'host_invalid_placement', 'inspect_trace_invalid_placement', 'inspect_trace_generator']);
const at = (/** @type {any} */ d) => `${d.code}@${d.span.start}:${d.span.stop}`;
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	if (!r.treesWellFormed) throw new Error(`${c.name}: the syntax trees are not well-formed (TreesWF)`);
	if (!r.treesShaped) throw new Error(`${c.name}: a binding position of the syntax trees has no binding pattern (Shaped)`);
	const tree = r.diagnostics.filter((/** @type {any} */ d) => PLACEMENT.has(d.code));
	// the answers of the trees and of the oracle; the module codes of the two rules on
	// `inspect_trace_generator` have different spans (the call and its name)
	const codesOnly = (/** @type {any[]} */ ds) => ds.map(c.module ? (d) => d.code : at).sort().join();
	if (codesOnly(tree) !== codesOnly(r.oracle) && !c.oracleDiffers)
		throw new Error(`${c.name}: from the trees ${codesOnly(tree)}, from the oracle ${codesOnly(r.oracle)}`);
	const errors = [...new Set(r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code))];
	// the specification does not order early errors
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const outcome = errors[0] ?? 'compile';
	stats[outcome] = (stats[outcome] ?? 0) + 1;
	const options = c.options ? `\tcompileOptions: ${JSON.stringify(c.options)},\n` : '';
	const result = errors.length ? `\tkind: 'compile-error',\n${options}\terror: { code: '${errors[0]}' }\n` : `\tkind: 'compile'${options ? ',\n' + options.replace(/,\n$/, '') : ''}\n`;
	files.set(`${c.name}/${c.module ? 'main.svelte.js' : 'main.svelte'}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the placement of the runes of\n` +
			`// chapter 06 (formal/lean/SvelteStatic/Pkg06Props01.lean, Annex D, \`check-placement\`). Do not edit: regenerate.\n` +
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
	console.log(`90-formal-pkg-${KEY}: ${files.size / 2} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: files.size / 2, ...stats }, null, 1));
}
