#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-06-props-03) for the early errors of the
 * target of a props declaration and of the members of the props object, for the constant binding of
 * `$props.id()`, and for the warnings of props declarations, from the Lean model:
 * `svelte-model check-props` (formal/lean/SvelteStatic/Pkg06Props03*.lean), the function
 * `checkComponent` that the theorems of the package are about.
 *
 * - target-*: props.early.identifier, props.early.computed, props.early.nested,
 *   props.early.illegal-name;
 * - member-*: props.early.illegal-member;
 * - id-*: props.id.early.constant;
 * - ce-*: props.warn.custom-element;
 * - read-*, inspect-*: props.warn.referenced-locally, props.warn.referenced-locally-inspect,
 *   inspect.no-referenced-locally.
 *
 * The syntax trees and the keys of the patterns are those of `svelte/compiler` `parse`: only the
 * parser is taken from the reference. The expected codes are those of the model. A case with errors
 * of more than one code is an error of this script: the specification does not order them.
 *
 * Not generated, because the reference has a defect listed in Annex F: a string key that starts with
 * `$$` (`let { '$$slots': s } = $props()`), which 06-props/props-illegal-name-string-key tests; an
 * assignment to a `let` binding of `$props.id()` in a pattern or in the head of a `for`-`of` statement,
 * which 03-scoping/assign-props-id-destructure tests; a member or an assignment in the default value of
 * a pattern of an each or await block (sec-annex-f-block-pattern-unchecked); a use that precedes the
 * declaration; and a computed member whose key is the identifier `$$slots` (`rest[$$slots]`), which the
 * reference rejects.
 *
 *   node tools/lean-packages/06-props-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { codesInput, warningCodes } from '../lean-check/codes.js';
import { cpMap, esConverter } from '../lean-check/es.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const MODEL = process.env.SVELTE_MODEL ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const KEY = '06-props-03';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

// ---- the syntax trees --------------------------------------------------------------------------

/** The nodes that the model erases itself (ts.erase.static) and `esConverter` would remove. */
const KEEP = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression', 'ExportDefaultDeclaration']);

/** A copy of an ESTree node in which the nodes to keep have another type, so that `esConverter`
 *  writes them as `node`s. @param {any} n @returns {any} */
function mark(n) {
	if (Array.isArray(n)) return n.map(mark);
	if (!n || typeof n !== 'object' || n instanceof RegExp) return n;
	/** @type {any} */
	const o = {};
	for (const k of Object.keys(n)) o[k] = k === 'metadata' || k === 'loc' ? undefined : mark(n[k]);
	if (KEEP.has(o.type)) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.expression ?? o.declaration };
	if (o.type === 'ExportNamedDeclaration' && o.declaration) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.declaration };
	return o;
}

/** Removes the prefix of `mark`. @param {any} t @returns {any} */
const unmark = (t) => JSON.parse(JSON.stringify(t).replaceAll('"type":"Keep:', '"type":"'));

const TEMPLATE = /^(Root|Fragment|Text|Comment|.*Tag|.*Block|Attribute|SpreadAttribute|.*Directive|RegularElement|Component|Svelte[A-Z].*|SlotElement|TitleElement)$/;

/** The syntax trees of the statements of the scripts and of the JavaScript fragments of the template,
 *  and the keys of the properties of the object patterns that are not computed. @param {string} source */
function syntaxOf(source) {
	const ast = /** @type {any} */ (parse(source, { modern: true }));
	const cp = cpMap(source);
	const { conv } = esConverter(cp);
	/** @type {any[]} */
	const trees = [];
	/** @type {any[]} */
	const keys = [];
	const patterns = (/** @type {any} */ n) => {
		if (Array.isArray(n)) return void n.forEach(patterns);
		if (!n || typeof n !== 'object') return;
		if (n.type === 'ObjectPattern')
			for (const q of n.properties) {
				if (q.type !== 'Property' || q.computed) continue;
				const k = q.key;
				const key = k.type === 'Identifier' ? { name: { n: k.name } } : typeof k.value === 'string' ? { string: { value: k.value } } : { number: { text: String(k.value) } };
				keys.push({ sp: { start: cp[q.start], stop: cp[q.end] }, key });
			}
		for (const k of Object.keys(n)) if (k !== 'metadata' && k !== 'loc') patterns(n[k]);
	};
	const js = (/** @type {any} */ n) => {
		patterns(n);
		trees.push(unmark(conv(mark(n))));
	};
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
		for (const k of Object.keys(n)) {
			if (['metadata', 'module', 'instance', 'css', 'options', 'comments', 'loc'].includes(k)) continue;
			// the name of a snippet block is in the abstract syntax
			if (n.type === 'SnippetBlock' && k === 'expression') continue;
			visit(n[k]);
		}
	};
	visit(ast.fragment);
	if (ast.options) visit(ast.options.attributes);
	return { trees, keys };
}

// ---- the cases ---------------------------------------------------------------------------------

const IDENTIFIER = 'props.early.identifier';
const COMPUTED = 'props.early.computed';
const NESTED = 'props.early.nested';
const NAME = 'props.early.illegal-name';
const MEMBER = 'props.early.illegal-member';
const ID = 'props.id.early.constant';
const CE = 'props.warn.custom-element';
const LOCAL = 'props.warn.referenced-locally';
const INSPECT = 'props.warn.referenced-locally-inspect';
const NO_LOCAL = 'inspect.no-referenced-locally';

/** @typedef {{ name: string, spec: string[], description: string, source: string, options?: any }} Case */
/** @type {Case[]} */
const cases = [];
const indent = (/** @type {string} */ s) => s.replace(/^(?=.)/gm, '\t');
const script = (/** @type {string} */ code, attrs = '') => `<script${attrs}>\n${indent(code)}\n</script>\n`;
/** @param {string} name @param {string[]} spec @param {string} description @param {string} source @param {any} [options] */
const add = (name, spec, description, source, options) => cases.push({ name, spec, description, source, options });

// the target
add('target-array', [IDENTIFIER], 'an array pattern as the target of $props()', script('let [a] = $props();'));
add('target-array-declarator', [IDENTIFIER], 'an array pattern as the target of $props() after another declarator, in a var declaration that is the body of an if statement', script('if (Math.random() < 2) var x = 1, [] = $props();'));
add('target-computed', [COMPUTED], 'a computed key after another property', script("const k = 'a';\nlet { b, [k]: a } = $props();"));
add('target-computed-literal', [COMPUTED], 'a string literal as a computed key, with an initializer', script("let { ['a']: a = 1 } = $props();"));
add('target-nested-object', [NESTED], 'an object pattern as the element of a property', script('let { a: { b } } = $props();'));
add('target-nested-array', [NESTED], 'an array pattern as the element of a property, before the rest property', script('let { a: [b], ...rest } = $props();'));
add('target-nested-default', [NESTED], 'an object pattern with an initializer as the element of a property', script('let { x, a: { b } = {} } = $props();'));
add('target-nested-bindable', [NESTED], 'an array pattern with the initializer $bindable() as the element of a property', script('let { a: [b] = $bindable() } = $props();'));
add('target-name', [NAME], 'a prop name that starts with $$', script('let { $$slots: slots } = $props();'));
add('target-name-only', [NAME], 'the prop name $$, with an initializer, after another property', script('let { a, $$: b = 1 } = $props();'));
add('target-accepted', [IDENTIFIER, COMPUTED, NESTED, NAME], 'the pattern form with every kind of property that is accepted, and prop names that do not start with $$', script("let { a, b = 1, $c: c, d$$: d, 'data-e': e, '$': f = 2, 1: g, 0x10: h, 1.5: i = 3, j = $bindable(), k: l = $bindable({}), ...rest } = $props();"));
add('target-identifier', [IDENTIFIER], 'the identifier form, with other declarators that have patterns', script('let [x] = [1], props = $props(), { y: [z] } = { y: [2] };'));
add('target-ts', [NESTED], 'an array pattern as the element of a property of a $props() call in an as expression', script('let { a: [b] } = $props() as any;', ' lang="ts"'));

// members of the props object
add('member-rest', [MEMBER], 'a member that starts with $$ of the rest binding in the script', script('let { a, ...rest } = $props();\nexport const f = () => rest.$$slots;'));
add('member-identifier', [MEMBER], 'a member that starts with $$ of the binding of the identifier form, as an assignment target in a nested function', script('let p = $props();\nexport function f() {\n\treturn () => (p.$$x = 1);\n}'));
add('member-template', [MEMBER], 'a member that starts with $$ in nested blocks of the template', `${script('let props = $props();')}\n{#if true}\n\t{#each [1] as x (x)}\n\t\t<p title={x + props.$$events}></p>\n\t{/each}\n{/if}\n`);
add('member-chain', [MEMBER], 'a member that starts with $$ in an optional chain in an event attribute', `${script('let { ...others } = $props();')}\n<button onclick={() => console.log(others?.$$legacy.x)}>x</button>\n`);
add('member-snippet', [MEMBER], 'a member that starts with $$ in a const tag in a snippet', `${script('let props = $props();')}\n{#snippet s(a)}{@const b = [a, props.$$slots]}{b}{/snippet}\n{@render s(1)}\n`);
add('member-ts', [MEMBER], 'a member that starts with $$ of a non-null assertion', script('let props = $props();\nexport const f = () => props!.$$slots;', ' lang="ts"'));
add(
	'member-accepted',
	[MEMBER],
	'computed members, names with one $, names that contain $$, members of a member, of a prop and of a parameter that shadows the rest binding',
	`${script("let { a, ...rest } = $props();\nconst o = { $$x: 1 };\nexport const f = () => [rest['$$slots'], rest[`$$x`], rest.$foo, rest.x$$, rest.x.$$y, a.$$x, o.$$x];\nexport const g = (rest) => rest.$$x;")}\n<p>{rest['$$events']}{a.$$x}{String(() => rest.$foo)}</p>\n{#each [{}] as rest}{rest.$$x}{/each}\n`
);
/** Positions of an expression in the template: key, description, source. @type {Array<[string, string, string]>} */
const POSITIONS = [
	['class', 'the value of a class: directive', '<p class:a={props.$$x}></p>'],
	['style', 'the value of a style: directive', '<p style:color={props.$$x}></p>'],
	['spread', 'a spread attribute', '<p {...props.$$x}></p>'],
	['attach', 'an attachment', '<p {@attach props.$$x}></p>'],
	['bind', 'the getter of a bind: directive', '<input bind:value={() => props.$$x, () => {}} />'],
	['bind-value', 'the expression of a bind: directive', '<input bind:value={props.$$x} />'],
	['this', 'the this attribute of svelte:element', '<svelte:element this={props.$$x}></svelte:element>'],
	['html', 'an html tag', '{@html props.$$x}'],
	['render', 'an argument of a render tag', '{#snippet s(a)}{a}{/snippet}\n{@render s(props.$$x)}'],
	['snippet-default', 'the default value of a snippet parameter', '{#snippet s(a = props.$$x)}{a}{/snippet}\n{@render s()}'],
	['each', 'the expression of an each block', '{#each props.$$x as x}{x}{/each}'],
	['each-key', 'the key of an each block', '{#each [1] as x (props.$$x)}{x}{/each}'],
	['else-if', 'the test of an else if branch', '{#if props.a}a{:else if props.$$x}b{/if}'],
	['key', 'the expression of a key block', '{#key props.$$x}a{/key}'],
	['await', 'the expression of an await block', '{#await props.$$x}a{:then x}{x}{/await}'],
	['then', 'the content of a then clause', '{#await 1 then x}{x}{props.$$x}{/await}'],
	['window', 'an event attribute of svelte:window', '<svelte:window onclick={() => props.$$x} />'],
	['head', 'the content of svelte:head', '<svelte:head><title>{props.$$x}</title></svelte:head>'],
	['component', 'an attribute of a component', '<props.a b={props.$$x} />']
];
for (const [k, d, source] of POSITIONS) add(`member-at-${k}`, [MEMBER], `a member that starts with $$ of the binding of the identifier form in ${d}`, `${script('let props = $props();')}\n${source}\n`);
add('member-class', [MEMBER], 'a member that starts with $$ of the rest binding in a class field', script('let { ...rest } = $props();\nexport class C {\n\tx = rest.$$x;\n}'));
add('member-pattern', [MEMBER], 'a member that starts with $$ of the rest binding as a target in a destructuring pattern', script('let { ...rest } = $props();\nexport const f = () => ([{ a: rest.$$x }] = [{ a: 1 }]);'));

// $props.id()
add('id-let', [ID], 'an assignment to a let binding of $props.id()', script("let id = $props.id();\nid = 'x';"));
add('id-var', [ID], 'a compound assignment to a var binding of $props.id() in a function', script("var id = $props.id();\nexport function f() {\n\tid += 'x';\n}"));
add('id-const', [ID], 'an assignment to a const binding of $props.id()', script("const id = $props.id();\nexport const f = () => (id = 'x');"));
add('id-update', [ID], 'an update of a let binding of $props.id(), declared after another declarator', script('let x = 1, id = $props.id();\nexport const f = () => [x, id++];'));
add('id-pattern', [ID], 'an assignment to a const binding of $props.id() in a destructuring pattern', script("const id = $props.id();\nlet x;\nexport const f = () => ([x, { y: id }] = [1, { y: 'x' }]);"));
add('id-template', [ID], 'an assignment to a let binding of $props.id() in an event attribute', `${script('let id = $props.id();')}\n<button onclick={() => (id = 'x')}>{id}</button>\n`);
add('id-bind-let', [ID], 'a bind: directive with a let binding of $props.id()', `${script('let id = $props.id();')}\n<input bind:value={id} />\n`);
add('id-bind-const', [ID], 'a bind: directive with a const binding of $props.id()', `${script('const id = $props.id();')}\n<input bind:value={id} />\n`);
add('id-accepted', [ID], 'reads of a let binding of $props.id(), assignments to its members and to a parameter that shadows it', `${script("let id = $props.id();\nexport const f = () => (id.x = 1);\nexport const g = (id) => (id = 'x');\nexport const h = [id, `${id}-x`];")}\n<p {id}>{id}</p>\n`);

// custom elements
const ON = { customElement: true };
const options = (/** @type {string} */ v) => `<svelte:options customElement=${v} />\n\n`;
const WHOLE = script('let props = $props();');
const REST = script('let { a, ...rest } = $props();');
const PLAIN = script('let { a, b = 1 } = $props();');
add('ce-identifier', [CE], 'the identifier form in a custom element without customElement options', WHOLE, ON);
add('ce-rest', [CE], 'a rest property in a custom element without customElement options', REST, ON);
add('ce-pattern', [CE], 'a pattern without a rest property in a custom element', PLAIN, ON);
add('ce-tag', [CE], 'the identifier form in a custom element with a tag name', options('"x-a"') + WHOLE, ON);
add('ce-object', [CE], 'a rest property in a custom element with customElement options that have no props property', options("{{ tag: 'x-a', shadow: 'none' }}") + REST, ON);
add('ce-props', [CE], 'the identifier form in a custom element with an empty props property', options("{{ tag: 'x-a', props: {} }}") + WHOLE, ON);
add('ce-props-rest', [CE], 'a rest property in a custom element with a props property', options("{{ props: { a: { type: 'Number' } } }}") + REST, ON);
add('ce-null', [CE], 'the identifier form in a component whose customElement attribute is null and whose compile option is true', options('{null}') + WHOLE, ON);
add('ce-attribute', [CE], 'the identifier form in a component whose customElement attribute has a tag name, without the compile option', options('"x-a"') + WHOLE);
add('ce-attribute-object', [CE], 'a rest property in a component whose customElement attribute is an object without a props property, without the compile option', options("{{ tag: 'x-a' }}") + REST);
add('ce-attribute-props', [CE], 'a rest property in a component whose customElement attribute has a props property, without the compile option', options("{{ tag: 'x-a', props: { a: {} } }}") + REST);
add('ce-off', [CE], 'the identifier form in a component that is not a custom element', WHOLE);

// reads
/** The kinds of bindings: key, declaration of the binding `v`, description. @type {Array<[string, string, string]>} */
const KINDS = [
	['prop', 'let { v } = $props();', 'a prop'],
	['fallback', 'let { x: v = 1 } = $props();', 'a renamed prop with a fallback'],
	['bindable', 'let { v = $bindable(1) } = $props();', 'a bindable prop'],
	['rest', 'let { a, ...v } = $props();', 'the rest binding'],
	['identifier', 'const v = $props();', 'the binding of the identifier form']
];
for (const [k, decl, d] of KINDS) {
	add(
		`read-${k}`,
		[LOCAL],
		`reads of ${d} at the top level of the script: in an initializer, an argument, a block, the object of a member access, a class field and a static block`,
		script(`${decl}\nconst c = [v];\nconsole.log(v);\nif (c) {\n\tconsole.log(v.x);\n}\nclass C {\n\tx = v;\n\tstatic {\n\t\tconsole.log(v);\n\t}\n}\nconsole.log(C);`)
	);
}
for (const [k, decl, d] of KINDS.filter(([k]) => k !== 'fallback' && k !== 'bindable'))
	add(
		`read-exempt-${k}`,
		[LOCAL],
		`reads of ${d} in functions, in the expression of a derived, in the function of $derived.by and of $effect, and in the template`,
		`${script(`${decl}\nexport function f() {\n\treturn v;\n}\nconst g = (p = v) => [p, () => v];\nconst d = $derived(v), e = $derived.by(() => [v, d]);\n$effect(() => console.log(v, g, e));`)}\n<button title={String(v)} onclick={() => v}>{v}{#if v}{[v].length}{/if}</button>\n`
	);
add('read-props-fallback', [LOCAL], 'reads of a prop in the fallback expressions of the props declaration', script('let { v, a = v, b = [v, { v }], c = $bindable(v) } = $props();\nexport const f = () => [a, b, c];'));
add('read-other-fallback', [LOCAL], 'a read of a prop in the default value of a pattern that is not a props declaration', script('let { v } = $props();\nlet { a = v } = {};\nexport const f = () => a;'));
add('read-written', [LOCAL], 'the left operands of assignments and the operands of updates are not reads; an identifier in an assignment pattern is one', script('let { v } = $props();\nv = 1;\nv += 1;\nv++;\n[v] = [1];'));
add('read-shadowed', [LOCAL], 'a block binding that shadows a prop is not the prop', script('let { v } = $props();\n{\n\tlet v = 1;\n\tconsole.log(v);\n}\nexport const f = () => v;'));
add('read-statements', [LOCAL], 'reads of a prop in the heads of statements, in a pattern of a for-of head, in a computed key, in a class heritage and in the argument of $state', script('let { v } = $props();\nfor (const x of v) console.log(x);\nfor (let i = v; i < v; i += v);\nswitch (v) {\n\tcase v:\n}\nclass C extends v {\n\t[v] = 1;\n}\nlet s = $state(v);\nlet { [v]: k } = { a: 1 };\nexport const f = () => [C, s, k];'));
add('read-rune-functions', [LOCAL], 'a prop that is the function argument of $derived.by and of $effect is read', script('let { v } = $props();\nconst d = $derived.by(v);\n$effect(v);\nexport const f = () => d;'));
add('read-specifier', [LOCAL], 'the local name of an export specifier is not a read', script('let v = $props();\nexport { v };'));
add('read-ts', [LOCAL], 'a read of a prop in an as expression, with a type annotation of the props declaration', script('let { v }: { v: number } = $props();\nconsole.log(v as any);', ' lang="ts"'));

// $inspect
/** The variables of the $inspect tests: key, declaration of `v`, requirements, description. @type {Array<[string, string, string[], string]>} */
const INSPECTED = [
	['prop', 'let { v } = $props();', [INSPECT, NO_LOCAL], 'a prop'],
	['rest', 'let { ...v } = $props();', [INSPECT], 'the rest binding'],
	['identifier', 'let v = $props();', [INSPECT], 'the binding of the identifier form'],
	['state', 'let v = $state(() => {});\nv = console.log;', [INSPECT, NO_LOCAL], 'a reassigned state variable']
];
for (const [k, decl, spec, d] of INSPECTED) {
	add(`inspect-${k}`, spec, `reads of ${d} in the arguments of $inspect, with and without .with, at any depth of the arguments`, script(`${decl}\n$inspect(v);\n$inspect(1, { x: [v] });\n$inspect(v).with(console.log);\n$inspect(1, v ? 1 : 2).with(() => {});`));
	add(`inspect-callback-${k}`, [INSPECT], `a read of ${d} as the callback of .with is not exempt, also when the argument of $inspect reads it`, script(`${decl}\n$inspect(v).with(v);`));
}
add('inspect-callback-nested', [INSPECT], 'the reads of a prop in a callback expression that is a conditional expression with a function', script('let { a, b } = $props();\n$inspect(1).with(a ? b : () => [a, b]);'));
add('inspect-callback-member', [INSPECT], 'the read of the props object in a callback expression that is a member access', script('let props = $props();\n$inspect(props.a).with(props.b);'));
add('inspect-control', [NO_LOCAL], 'reads of a prop and of a reassigned state variable outside $inspect, next to reads in its arguments', script('let { a } = $props();\nlet s = $state(0);\ns = 1;\n$inspect(a, s);\nconsole.log(a, s);'));

// ---- the model ---------------------------------------------------------------------------------

const warnings = warningCodes(ROOT);
const inputs = cases.map((c) => ({
	...codesInput(convert(c.source, c.options ?? {}), c.source, c.options ?? {}, { filename: 'main.svelte', warnings }),
	...syntaxOf(c.source)
}));
/** The warning about the missing compile option, of another requirement (`check-codes`), which a
 *  component with a customElement attribute and without the option has in addition. */
const MISSING = 'options_missing_custom_element';
const others = JSON.parse(execFileSync(MODEL, ['check-codes'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));
const outs = JSON.parse(execFileSync(MODEL, ['check-props'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	const codes = (/** @type {string} */ sev) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === sev).map((/** @type {any} */ d) => d.code);
	const errors = [...new Set(codes('error'))];
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const missing = others[k].diagnostics.filter((/** @type {any} */ d) => d.code === MISSING).map((/** @type {any} */ d) => d.code);
	const found = [...missing, ...codes('warning')];
	const kind = errors.length ? 'compile-error' : found.length ? 'compile-warning' : 'compile';
	const outcome = errors[0] ?? (found.length ? found[found.length - 1] : 'accepted');
	stats[outcome] = (stats[outcome] ?? 0) + 1;
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the props declarations\n` +
			`// (formal/lean/SvelteStatic/Pkg06Props03*.lean, Annex D, \`check-props\`). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n\tkind: '${kind}',\n` +
			(c.options ? `\tcompileOptions: ${JSON.stringify(c.options)},\n` : '') +
			(errors.length ? `\terror: { code: '${errors[0]}' }` : `\twarnings: ${JSON.stringify(found)}`) +
			`\n});\n`
	);
});
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');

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
