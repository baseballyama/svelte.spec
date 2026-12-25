#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-05-derived-effects-01) for the static rules
 * of `$derived` and `$effect` (sec-derived-early-errors, sec-derived-warnings,
 * sec-effects-early-errors, sec-effect-root) and for component exports that are deriveds, from the
 * Lean model: `svelte-model pkg-05-derived-effects-01` (formal/lean/SvelteStatic/
 * Pkg05DerivedEffects01*.lean) and `pkg-05-derived-effects-01-exports` (formal/lean/SvelteRender/
 * Pkg05DerivedEffects01*.lean), the definitions that the theorems of the package are about:
 *
 * - args-*: the five runes with 0, 1 and 2 arguments and with a spread argument (derived.arguments,
 *   effect.arguments, effect.root.arguments);
 * - place-*: `$derived`, `$derived.by`, `$effect` and `$effect.pre` at positions of a component and of
 *   a Svelte module (derived.placement.invalid, derived.placement.valid, effect.placement);
 * - ts-*: TypeScript-only syntax around `$effect` and `$effect.pre` (effect.placement.ts);
 * - export-*: exports of deriveds (derived.export, derived.export.instance-specifier);
 * - const-*, bind-*: assignments to and bindings of deriveds (derived.override.const,
 *   derived.override.const-binding);
 * - read-*: reads of deriveds in the scope of the same function and elsewhere
 *   (derived.referenced-locally);
 * - value-*: reads of the exports of a component instance after writes
 *   (derived.export.instance-specifier).
 *
 * The syntax trees are those of `svelte/compiler` `parse`: only the parser is taken from the
 * reference, and the diagnostics are those of the model. A program with errors of several codes is
 * left out unless the specification says which one is reported.
 *
 * Not generated, because the reference has a defect listed in Annex F: a constructor that returns
 * or throws the assignment (`return this.x = $derived(...)`, see derived.placement.valid), and a
 * derived declared and read in the same class static block of a Svelte module; or a defect that the
 * package reported: an export specifier or a default export before the declaration of the derived
 * (`export { d }; const d = $derived(1);` in a Svelte module or a module script is accepted and gives
 * invalid JavaScript); a read before the declaration (`d; var d = $derived(1);`, no warning); a
 * derived declared and read in a function in the default value of a parameter (`function f(a = () => {
 * let w = $derived(1); return w; }) {}`, no warning); and any call or assignment in the pattern of an
 * each block or of a then or catch clause (`{#each xs as { x = $derived(1) }}`, no error).
 * Svelte modules with TypeScript are not generated: the harness removes the types before it calls the
 * compiler.
 *
 *   node tools/lean-packages/05-derived-effects-01.js [--check]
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
import { cpMap, esConverter } from '../lean-check/es.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const MODEL = process.env.SVELTE_MODEL ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-05-derived-effects-01');
const check = process.argv.includes('--check');

/** Runs a command of the model on one input or an array of inputs. @param {string} cmd @param {any} input */
const model = (cmd, input) => JSON.parse(execFileSync(MODEL, [cmd], { input: JSON.stringify(input), maxBuffer: 1 << 28 }).toString());

// ---- the syntax trees --------------------------------------------------------------------------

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

/** The input of the model for a file. @param {string} file @param {string} source */
function inputOf(file, source) {
	if (file.endsWith('.svelte')) return { component: convert(source).component, trees: treesOf(source).trees };
	const ts = file.endsWith('.ts') ? ' lang="ts"' : '';
	return { roots: treesOf(`<script module${ts}>${source}</script>`).trees };
}

// ---- the static cases --------------------------------------------------------------------------

const ARGS = 'derived.arguments';
const EARGS = 'effect.arguments';
const RARGS = 'effect.root.arguments';
const INVALID = 'derived.placement.invalid';
const VALID = 'derived.placement.valid';
const PLACE = 'effect.placement';
const TS = 'effect.placement.ts';
const EXPORT = 'derived.export';
const SPECIFIER = 'derived.export.instance-specifier';
const CONST = 'derived.override.const';
const BIND = 'derived.override.const-binding';
const LOCAL = 'derived.referenced-locally';

/** @type {Array<{ name: string, spec: string[], description: string, file: string, source: string }>} */
const cases = [];
const add = (/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {string} */ source, file = 'main.svelte') =>
	cases.push({ name, spec, description, file, source: source.endsWith('\n') ? source : source + '\n' });

const indent = (/** @type {string} */ s) => s.replace(/^(?=.)/gm, '\t');
/** The places of a statement: key, file, wrapper, description. @type {Array<[string, string, (s: string) => string, string]>} */
const PLACES = [
	['module', 'main.svelte.js', (s) => s, 'a Svelte module'],
	['instance', 'main.svelte', (s) => `<script>\n${indent(s)}\n</script>`, 'the instance script'],
	['module-script', 'main.svelte', (s) => `<script module>\n${indent(s)}\n</script>`, 'the module script of a component']
];

const FN = '() => {}';
/** The runes: key, callee, one argument, a second argument, requirement of the arguments, statement. @type {Array<[string, string, string, string, (c: string) => string]>} */
const RUNES = [
	['derived', '$derived', '1', ARGS, (c) => `let x = ${c};`],
	['derived-by', '$derived.by', '() => 1', ARGS, (c) => `let x = ${c};`],
	['effect', '$effect', FN, EARGS, (c) => `${c};`],
	['effect-pre', '$effect.pre', FN, EARGS, (c) => `${c};`],
	['effect-root', '$effect.root', FN, RARGS, (c) => `let x = ${c};`]
];

for (const [k, callee, arg, spec, stmt] of RUNES)
	for (const [n, args, d] of [
		['0', '', 'no argument'],
		['1', arg, 'one argument'],
		['2', `${arg}, ${arg}`, 'two arguments']
	])
		for (const [pk, file, wrap, pd] of PLACES) add(`args-${k}-${n}-${pk}`, [spec], `${callee} with ${d} in ${pd}`, wrap(stmt(`${callee}(${args})`)), file);
/** Spread arguments: one spread argument is one argument, and is rejected by the rule of spread
 *  arguments (state.rune.spread), not by the rule of the number of arguments. */
for (const [k, callee, arg, spec, stmt] of RUNES)
	for (const [pk, file, wrap, pd] of PLACES.slice(0, 2)) add(`args-${k}-spread-${pk}`, [spec, 'state.rune.spread'], `${callee} with one spread argument in ${pd}`, wrap(stmt(`${callee}(...[${arg}])`)), file);
/** A call with no argument in the template: key, markup with R for the callee, description. */
for (const [k, callee, , spec] of RUNES.slice(2))
	for (const [n, tpl, d] of [
		['arrow', '<button onclick={() => { R(); }}>x</button>', 'a function of an event attribute'],
		['nested', '{#if true}{#each [1] as x (x)}<p>{String(() => { R(); })}</p>{/each}{/if}', 'a function in nested blocks']
	])
		add(`args-${k}-template-${n}`, [spec], `${callee} with no argument in ${d}`, tpl.replace('R', callee));
for (const [n, args] of [['0', ''], ['2', '1, 2']]) add(`args-derived-tag-${n}`, [ARGS], `$derived with ${n} arguments in a declaration tag`, `{let x = $derived(${args})}`);
for (const [n, args] of [['0', ''], ['2', `${FN}, ${FN}`]]) add(`args-effect-handler-${n}`, [EARGS], `$effect with ${n} arguments in the function of an event attribute`, `<button onclick={() => { $effect(${args}); }}>x</button>`);
add('args-derived-shadowed', [ARGS], 'a parameter named $derived is not a rune: two arguments are accepted', PLACES[1][2]('function f($derived) {\n\treturn $derived(1, 2);\n}\nf(() => 1);'));

/** Positions: key, source with R for the call, description. @type {Array<[string, string, string]>} */
const POSITIONS = [
	['let', 'let x = R;', 'the initializer of a let declaration'],
	['const', 'const x = R;', 'the initializer of a const declaration'],
	['var', 'var x = R;', 'the initializer of a var declaration'],
	['let-optional', 'let x = O;', 'the initializer of a declaration, called with an optional call'],
	['optional', 'O;', 'an expression statement, called with an optional call'],
	['pattern', 'let { a, b: [c = 1, ...r] } = R;', 'the initializer of a destructuring declaration'],
	['fn', 'function f() {\n\tlet x = R;\n}\nf();', 'the initializer of a declaration in a nested function'],
	['block', '{\n\tlet x = R;\n}', 'the initializer of a declaration in a block'],
	['statement', 'R;', 'an expression statement'],
	['fn-statement', 'function f() {\n\tR;\n}\nf();', 'an expression statement in a nested function'],
	['if-statement', 'if (Math.random() > 0.5) R;', 'an expression statement that is the branch of an if statement'],
	['argument', 'console.log(R);', 'an argument'],
	['sequence', '(0, R);', 'an operand of a sequence expression'],
	['parenthesized', '(R);', 'a parenthesized expression statement'],
	['return', 'function f() {\n\treturn R;\n}\nf();', 'the argument of a return statement'],
	['arrow', 'const f = () => R;\nf();', 'the expression body of an arrow function'],
	['assign', 'let x;\nx = R;\nconsole.log(() => x);', 'the right operand of an assignment to a variable'],
	['member', 'let x = R.y;', 'the object of a member access'],
	['default', 'let { x = R } = {};', 'a destructuring default'],
	['field', 'class C {\n\tx = R;\n}\nnew C();', 'the value of a public class field'],
	['field-private', 'class C {\n\t#x = R;\n\tget x() {\n\t\treturn this.#x;\n\t}\n}\nnew C();', 'the value of a private class field'],
	['field-static', 'class C {\n\tstatic x = R;\n}\nnew C();', 'the value of a static class field'],
	['field-computed', "class C {\n\t['x'] = R;\n}\nnew C();", 'the value of a computed class field'],
	['ctor', 'class C {\n\tconstructor() {\n\t\tthis.x = R;\n\t}\n}\nnew C();', 'an assignment to this.x in a constructor'],
	['ctor-private', 'class C {\n\t#x;\n\tconstructor() {\n\t\tthis.#x = R;\n\t}\n\tget x() {\n\t\treturn this.#x;\n\t}\n}\nnew C();', 'an assignment to this.#x in a constructor'],
	['ctor-literal', "class C {\n\tconstructor() {\n\t\tthis['x'] = R;\n\t\tthis[0] = R;\n\t}\n}\nnew C();", 'assignments to literal keys of this in a constructor'],
	['ctor-template', 'class C {\n\tconstructor() {\n\t\tthis[`x`] = R;\n\t}\n}\nnew C();', 'an assignment to a template literal key of this in a constructor'],
	['ctor-block', 'class C {\n\tconstructor() {\n\t\t{\n\t\t\tthis.x = R;\n\t\t}\n\t}\n}\nnew C();', 'an assignment to this.x in a block of a constructor'],
	['ctor-arrow', 'class C {\n\tconstructor() {\n\t\tconst g = () => {\n\t\t\tthis.x = R;\n\t\t};\n\t\tg();\n\t}\n}\nnew C();', 'an assignment to this.x in a function of a constructor'],
	['ctor-operator', 'class C {\n\tconstructor() {\n\t\tthis.x ??= R;\n\t}\n}\nnew C();', 'the right operand of a logical assignment to this.x in a constructor'],
	['ctor-sequence', 'class C {\n\tconstructor() {\n\t\tthis.x = R, 1;\n\t}\n}\nnew C();', 'an assignment to this.x in a sequence expression in a constructor'],
	['ctor-if', 'class C {\n\tconstructor() {\n\t\tif (Math.random() > 0.5) this.x = R;\n\t}\n}\nnew C();', 'an assignment to this.x that is the branch of an if statement in a constructor'],
	['ctor-member', 'class C {\n\ta = {};\n\tconstructor() {\n\t\tthis.a.b = R;\n\t}\n}\nnew C();', 'an assignment to a property of this.a in a constructor'],
	['ctor-param', 'class C {\n\tconstructor(x = R) {\n\t\tconsole.log(x);\n\t}\n}\nnew C();', 'the default value of a parameter of a constructor'],
	['field-array', 'class C {\n\tx = [R];\n}\nnew C();', 'an element of an array in a class field'],
	['setter', 'class C {\n\tset x(v) {\n\t\tthis.y = R;\n\t}\n}\nnew C();', 'an assignment to this.y in a setter'],
	['static-assign', 'class C {\n\tstatic {\n\t\tthis.x = R;\n\t}\n}\nnew C();', 'an assignment to this.x in a static block'],
	['static-let', 'class C {\n\tstatic {\n\t\tlet x = R;\n\t}\n}\nnew C();', 'the initializer of a declaration in a static block'],
	['for', 'for (let x = R; ; ) break;', 'the initializer of a declaration of a for statement'],
	['for-of', 'for (const x of [R]) console.log(x);', 'an element of the array of a for-of statement'],
	['label', 'L: R;', 'a labeled expression statement'],
	['loop', 'while (Math.random() > 2) R;', 'the expression statement that is the body of a loop'],
	['method', 'class C {\n\tm() {\n\t\tthis.x = R;\n\t}\n}\nnew C();', 'an assignment to this.x in a method']
];
for (const [k, callee, arg] of RUNES.slice(0, 4)) {
	const derived = k.startsWith('derived');
	for (const [pk, tpl, d] of POSITIONS)
		for (const [qk, file, wrap, qd] of k === 'derived' || k === 'effect-pre' || k === 'effect' ? PLACES.slice(1) : PLACES.slice(1, 2))
			add(`place-${k}-${pk}-${qk}`, [derived ? 'D' : PLACE], `${callee} as ${d} in ${qd}`, wrap(tpl.replaceAll('R', `${callee}(${arg})`).replaceAll('O', `${callee}?.(${arg})`)), file);
	/** @type {Array<[string, string, string]>} */
	const tags = [
		['tag', '{R}', 'an expression tag'],
		['tag-argument', '{String(R)}', 'an argument in an expression tag'],
		['attribute', '<p title={R}>x</p>', 'an attribute value'],
		['const-tag', '{#if true}{@const x = R}{x}{/if}', 'the initializer of a const tag'],
		['declaration-tag', '{const x = R}', 'the initializer of a declaration tag'],
		['if', '{#if R}x{/if}', 'the test of an if block'],
		['handler', '<button onclick={() => { R; }}>x</button>', 'an expression statement in a function of the template'],
		['handler-arrow', '<button onclick={() => R}>x</button>', 'the expression body of a function of the template'],
		['handler-let', '<button onclick={() => { let x = R; }}>x</button>', 'the initializer of a declaration in a function of the template'],
		['else-if', '{#if Math.random() > 2}a{:else if R}x{/if}', 'the test of an else if branch'],
		['each', '{#each [R] as x}{x}{/each}', 'an element of the array of an each block'],
		['each-key', '{#each [1] as x (R)}{x}{/each}', 'the key of an each block'],
		['await', '{#await R}x{/await}', 'the expression of an await block'],
		['key', '{#key R}x{/key}', 'the expression of a key block'],
		['class', '<p class:a={R}>x</p>', 'the value of a class directive'],
		['spread', '<p {...R}>x</p>', 'a spread attribute'],
		['attach', '<p {@attach R}>x</p>', 'an attachment'],
		['this', '<svelte:element this={R}>x</svelte:element>', 'the this attribute of <svelte:element>'],
		['title', '<svelte:head><title>{R}</title></svelte:head>', 'the content of a title element'],
		['const-tag-handler', '{#if true}{@const f = () => { R; }}<button onclick={f}>x</button>{/if}', 'an expression statement in a function of a const tag'],
		['const-tag-pattern', '{#if true}{@const { x } = R}{x}{/if}', 'the initializer of a destructuring const tag'],
		['snippet', '{#snippet s(a = R)}{a}{/snippet}{@render s()}', 'the default value of a snippet parameter']
	];
	for (const [pk, tpl, d] of tags) add(`place-${k}-${pk}`, [derived ? 'D' : PLACE], `${callee} as ${d}`, tpl.replaceAll('R', `${callee}(${arg})`));
}
add('place-effect-nested', [PLACE], '$effect in the function of another effect', PLACES[1][2]('$effect(() => {\n\t$effect.pre(() => {});\n\t$effect(() => {});\n});'));

/** TypeScript wrappers of the call R. @type {Array<[string, string, string]>} */
const WRAPPERS = [
	['non-null', 'R!', 'a non-null assertion'],
	['satisfies', '(R satisfies any)', 'a satisfies expression'],
	['as', '(R as any)', 'an as expression'],
	['assertion', '(<any>R)', 'an angle-bracket type assertion'],
	['nested', '((R as unknown)! satisfies any)', 'nested TypeScript wrappers']
];
for (const [k, callee, arg] of RUNES.slice(2, 4))
	for (const [wk, w, d] of WRAPPERS)
		for (const [pk, tpl, pd] of [
			['statement', 'W;', 'an expression statement'],
			['const', 'const x = W;', 'the initializer of a declaration'],
			['argument', 'console.log(W);', 'an argument']
		]) {
			const s = tpl.replace('W', w.replace('R', `${callee}(${arg})`));
			add(`ts-${k}-${wk}-${pk}`, [TS, PLACE], `${d} around ${callee} as ${pd}`, `<script lang="ts">\n\t${s}\n</script>`);
		}
add('ts-effect-callee', [TS, PLACE], 'a non-null assertion around the callee', '<script lang="ts">\n\t$effect!(() => {});\n</script>');

for (const [callee, k] of [['$effect', 'effect'], ['$effect.pre', 'effect-pre']]) {
	add(`ts-${k}-handler-statement`, [TS, PLACE], `a non-null assertion around ${callee} as an expression statement in a function of the template`, `<script lang="ts">\n</script>\n\n<button onclick={() => { ${callee}(() => {})!; }}>x</button>`);
	add(`ts-${k}-handler-argument`, [TS, PLACE], `a non-null assertion around ${callee} as the expression body of a function of the template`, `<script lang="ts">\n</script>\n\n<button onclick={() => ${callee}(() => {})!}>x</button>`);
}

/** Exports: key, statements, description. @type {Array<[string, string, string]>} */
const EXPORTS = [
	['const', 'export const d = $derived(1);', 'export const of a derived'],
	['let', 'export let d = $derived(1);', 'export let of a derived'],
	['by', 'export const d = $derived.by(() => 1);', 'export const of a $derived.by'],
	['pattern', 'export const { a, b: [c = 1, ...r] } = $derived({ a: 1, b: [2] });', 'export const of a destructured derived'],
	['second', 'export const x = 1,\n\td = $derived(1);', 'an exported declaration whose second declarator is a derived'],
	['specifier', 'let d = $derived(1);\nexport { d };', 'an export specifier of a derived'],
	['specifier-as', 'let d = $derived(1);\nexport { d as e };', 'a renamed export specifier of a derived'],
	['specifier-pattern', 'let { d } = $derived({ d: 1 });\nexport { d };', 'an export specifier of a destructured derived'],
	['specifier-other', 'let d = $derived(1);\nlet x = () => d;\nexport { x };', 'an export specifier of a variable that is not a derived'],
	['default', 'let d = $derived(1);\nexport default d;', 'a default export of a derived'],
	['function', 'let d = $derived(1);\nexport const f = () => d;', 'an exported function that reads a derived']
];
for (const [k, s, d] of EXPORTS) for (const [pk, file, wrap, pd] of PLACES) add(`export-${k}-${pk}`, [pk === 'instance' && k.startsWith('specifier') ? SPECIFIER : EXPORT], `${d} in ${pd}`, wrap(s), file);
add('export-default-other-instance', [EXPORT], 'a default export of a component script, whatever it exports', PLACES[1][2]('export default 1;'));
add('export-default-specifier-instance', [EXPORT], 'an export specifier with the exported name default in the instance script', PLACES[1][2]('let d = $derived(1);\nexport { d as default };'));
add('export-specifier-default-module', [EXPORT], 'an export specifier of a derived with the exported name default in a Svelte module', 'let d = $derived(1);\nexport { d as default };', 'main.svelte.js');

/** Assignments: key, statements, description. @type {Array<[string, string, string]>} */
const ASSIGNS = [
	['assign', 'd = 2;', 'an assignment'],
	['compound', 'd += 2;', 'a compound assignment'],
	['update', 'd++;', 'an update expression'],
	['fn', 'function f() {\n\td = 2;\n}\nf();', 'an assignment in a nested function'],
	['array', '[d] = [2];', 'an array pattern'],
	['object', '({ a: d } = { a: 2 });', 'an object pattern'],
	['nested', '({ a: [, d] } = { a: [1, 2] });', 'nested patterns'],
	['member', 'd.x = 2;', 'an assignment to a property'],
	['shadowed', 'function f(d) {\n\td = 2;\n}\nf();', 'an assignment to a parameter of the same name']
];
for (const kind of ['const', 'let'])
	for (const [k, s, d] of ASSIGNS) for (const [pk, file, wrap, pd] of kind === 'const' ? PLACES : PLACES.slice(0, 2)) add(`const-${kind}-${k}-${pk}`, [CONST], `${d} whose target is a ${kind} derived, in ${pd}`, wrap(`${kind} d = $derived({});\n${s}`), file);
add('const-local', [CONST], 'an assignment to a const derived declared in a function', PLACES[1][2]('function f() {\n\tconst a = $derived(1);\n\ta = 2;\n}\nf();'));
add('const-local-module', [CONST], 'an assignment to a const derived declared in a function', 'export function f() {\n\tconst a = $derived(1);\n\ta = 2;\n}', 'main.svelte.js');
add('const-pattern', [CONST], 'an update of a name bound by a destructuring const derived', PLACES[1][2]('const { a: [x] } = $derived({ a: [1] });\nx++;'));
/** TypeScript wrappers of an assigned name are ignored (ts.erase.static). */
for (const kind of ['const', 'let'])
	for (const [k, t] of [['as', '(d as any) = 2;'], ['non-null', 'd!++;'], ['pattern', '[d!] = [2];'], ['assertion', '(<any>d) = 2;']]) add(`const-ts-${kind}-${k}`, [CONST], `an assignment to a ${kind} derived in a TypeScript wrapper`, `<script lang="ts">\n\t${kind} d = $derived(1);\n\t${t}\n</script>`);
add('const-let-directive', [CONST], 'an update of a const derived in the scope of a let: directive with a destructuring pattern', "<script>\n\tlet { C } = $props();\n\tconst d = $derived(1);\n</script>\n\n<C let:item={{ a, b: [c, ...r] }}><button onclick={() => d++}>{a}{c}{r}</button></C>");
add('const-let-directive-shadowed', [CONST, LOCAL], 'reads of a name that a destructuring let: directive declares, and that is also the name of a const derived', "<script>\n\tlet { C } = $props();\n\tconst d = $derived(1);\n</script>\n\n<C let:item={{ a: d }}><button onclick={() => console.log(d)}>{d}</button></C>\n{d}");
add('const-rest-argument', [CONST], 'an update of a const derived in the object of a rest target', PLACES[1][2]('const a = $derived(1);\nlet o = [];\n[...o[a++]] = [];'));
add('const-template', [CONST], 'an assignment to a const derived in a function of the template', '<script>\n\tconst d = $derived(1);\n</script>\n\n<button onclick={() => (d = 2)}>x</button>');
add('const-tag', [CONST], 'an assignment to a const derived of a declaration tag', '{const d = $derived(1)}\n<button onclick={() => d++}>x</button>');
add('const-template-shadowed', [CONST], 'an assignment to a parameter of a function of the template with the name of a const derived', '<script>\n\tconst d = $derived(1);\n</script>\n\n{d}\n<button onclick={(d) => (d = 2)}>x</button>');

/** Bindings: key, declaration, directive, description. @type {Array<[string, string, string, string]>} */
const BINDS = [
	['const', "const d = $derived('');", 'bind:value={d}', 'a const derived'],
	['const-by', "const d = $derived.by(() => '');", 'bind:value={d}', 'a const $derived.by'],
	['const-pattern', "const { d } = $derived({ d: '' });", 'bind:value={d}', 'a destructured const derived'],
	['const-quoted', "const d = $derived('');", 'bind:value="{d}"', 'a const derived, quoted'],
	['const-shorthand', "const value = $derived('');", 'bind:value', 'a const derived, without a value'],
	['const-member', "const d = $derived({ x: '' });", 'bind:value={d.x}', 'a property of a const derived'],
	['let', "let d = $derived('');", 'bind:value={d}', 'a let derived'],
	['let-by', "let d = $derived.by(() => '');", 'bind:value={d}', 'a let $derived.by'],
	['let-pattern', "let { a: [d] } = $derived({ a: [''] });", 'bind:value={d}', 'a destructured let derived'],
	['let-shorthand', "let value = $derived('');", 'bind:value', 'a let derived, without a value']
];
for (const [k, decl, dir, d] of BINDS) {
	add(`bind-${k}`, [BIND], `bind:value whose expression is ${d}`, `<script>\n\t${decl}\n</script>\n\n<input ${dir} />`);
	add(`bind-${k}-block`, [BIND], `bind:value in a block whose expression is ${d}`, `<script>\n\t${decl}\n</script>\n\n{#if true}\n\t<p><input ${dir} /></p>\n{/if}`);
}
add('bind-const-ts', [BIND], 'bind:value whose expression is a const derived in an as expression', "<script lang=\"ts\">\n\tconst d = $derived('');\n</script>\n\n<input bind:value={d as any} />");
add('bind-const-component', [BIND], 'a component binding whose expression is a const derived', "<script>\n\tlet { C } = $props();\n\tconst d = $derived('');\n</script>\n\n<C bind:x={d} />");

/** Other directives: key, markup, description. @type {Array<[string, string, string]>} */
const BIND_TARGETS = [
	['this', '<div bind:this={d}></div>', 'bind:this'],
	['checked', '<input type="checkbox" bind:checked={d} />', 'bind:checked'],
	['group', '<input type="radio" value="a" bind:group={d} />', 'bind:group'],
	['select', '<select bind:value={d}></select>', 'bind:value of a select element'],
	['dimension', '<div bind:clientWidth={d}></div>', 'bind:clientWidth'],
	['window', '<svelte:window bind:scrollY={d} />', 'a binding of <svelte:window>'],
	['document', '<svelte:document bind:activeElement={d} />', 'a binding of <svelte:document>'],
	['dynamic', "<svelte:element this={'div'} bind:this={d} />", 'bind:this of <svelte:element>'],
	['snippet', '{#snippet s()}<input bind:value={d} />{/snippet}{@render s()}', 'bind:value in a snippet']
];
for (const [k, s, d] of BIND_TARGETS) for (const kind of ['const', 'let']) add(`bind-${kind}-on-${k}`, [BIND], `${d}, whose expression is a ${kind} derived`, `<script>\n\t${kind} d = $derived(null);\n</script>\n\n${s}`);
add('bind-const-tag', [BIND], 'bind:value whose expression is a const derived of a declaration tag', "{const d = $derived('')}\n<input bind:value={d} />");
add('bind-let-tag', [BIND], 'bind:value whose expression is a let derived of a declaration tag', "{let d = $derived('')}\n<input bind:value={d} />");
add('bind-const-shadowed', [BIND], 'bind:value whose expression is a let derived of a fragment with the name of a const derived', "<script>\n\tconst d = $derived('');\n</script>\n\n{d}\n{#if true}\n\t{let d = $derived('')}\n\t<input bind:value={d} />\n{/if}");

/** Reads of the derived d: key, statements, description. @type {Array<[string, string, string]>} */
const READS = [
	['top', 'console.log(d);', 'an argument at the top level'],
	['block', '{\n\tconsole.log(d);\n}', 'a block'],
	['if', 'if (d) {\n\tconsole.log(1);\n}', 'the test of an if statement'],
	['twice', 'console.log(d, d);', 'two reads'],
	['function', 'function f() {\n\treturn d;\n}\nf();', 'a nested function'],
	['arrow', 'const f = () => d;\nf();', 'an arrow function'],
	['effect', '$effect(() => {\n\tconsole.log(d);\n});', 'the function of an effect'],
	['derived', 'let e = $derived(d + 1);\nconsole.log(() => e);', 'the expression of another derived'],
	['derived-by', 'let e = $derived.by(() => d);\nconsole.log(() => e);', 'the function of $derived.by'],
	['derived-by-direct', 'let e = $derived.by(d);\nconsole.log(() => e);', 'the argument of $derived.by itself'],
	['state', 'let e = $state(d);\nconsole.log(() => e);', 'the argument of $state'],
	['snapshot', 'let e = $state.snapshot(d);\nconsole.log(e);', 'the argument of $state.snapshot'],
	['root', '$effect.root(d);', 'the argument of $effect.root'],
	['inspect', '$inspect(d);', 'an argument of $inspect'],
	['inspect-nested', '$inspect([d, { d }]);', 'inside an argument of $inspect'],
	['inspect-with', '$inspect(d).with(d);', 'the arguments of $inspect and of its with'],
	['inspect-shadowed', 'function f($inspect) {\n\tlet v = $derived(1);\n\t$inspect(v);\n}\nf(() => d);', 'an argument of a parameter named $inspect'],
	['assign', 'd = 2;', 'the target of an assignment'],
	['compound', 'd += 2;', 'the target of a compound assignment'],
	['update', 'd++;', 'the operand of an update expression'],
	['assign-value', 'd = d + 1;', 'the value assigned to the derived itself'],
	['assign-member', 'd.x = 2;', 'the object of the target of an assignment'],
	['assign-pattern', '[d] = [2];', 'a destructuring target'],
	['field', 'class C {\n\tx = d;\n}\nnew C();', 'a class field initializer'],
	['static-block', 'class C {\n\tstatic {\n\t\tconsole.log(d);\n\t}\n}\nnew C();', 'a class static block'],
	['method', 'class C {\n\tm() {\n\t\treturn d;\n\t}\n}\nnew C();', 'a method'],
	['default', 'let { x = d } = {};\nconsole.log(x);', 'a destructuring default that is not of $props()'],
	['param-default', 'function f(x = d) {\n\treturn x;\n}\nf();', 'the default value of a parameter'],
	['template-literal', 'console.log(`${d}`);', 'a template literal'],
	['shadowed', 'function f(d) {\n\treturn d;\n}\nconsole.log(f(1));', 'a parameter of the same name'],
	['member', 'd.x;', 'the object of a member expression'],
	['call', 'console.log(typeof d, `${d}`);\nnew Map([[d, 1]]);', 'operands and elements'],
	['shorthand', 'console.log({ d }, { [d]: 1 });', 'a shorthand property and a computed key'],
	['for-of', 'for (const x of [d]) console.log(x);', 'the iterable of a for-of statement'],
	['for-of-head', 'for (d of [1]) console.log(1);', 'the head of a for-of statement'],
	['computed-key', 'class C {\n\t[d] = 1;\n}\nnew C();', 'a computed key of a class field'],
	['field-arrow', 'class C {\n\tx = () => d;\n}\nnew C();', 'a function in a class field initializer'],
	['raw', 'let e = $state.raw(d);\nconsole.log(() => e);', 'the argument of $state.raw'],
	['derived-pattern', 'let { e = d } = $derived({});\nconsole.log(() => e);', 'a destructuring default of a derived declaration'],
	['derived-operand', 'let e = d + 1;\nlet g = $derived(() => d);\nconsole.log(() => [e, g]);', 'an initializer, and a function in the expression of a derived'],
	['local-derived', 'let e = $derived.by(() => {\n\tlet w = $derived(1);\n\tconsole.log(w, d);\n\treturn () => w;\n});\nconsole.log(() => e);', 'reads in the function of $derived.by, which declares another derived and reads it'],
	['specifier', 'export { d as e };', 'the local name of an export specifier']
];
for (const [k, s, d] of READS) for (const [pk, file, wrap, pd] of k === 'specifier' ? PLACES.slice(1, 2) : PLACES) add(`read-${k}-${pk}`, [LOCAL], `a read of a derived in ${pd}: ${d}`, wrap(`let d = $derived(Object(1));\n${s}`), file);
add('read-pattern', [LOCAL], 'a read of a name bound by a destructuring derived', PLACES[1][2]('let { a: [x, ...r], b = 1 } = $derived({ a: [1] });\nconsole.log(x, b, r);'));
add('read-props-fallback', [LOCAL], 'a read of a derived in a fallback of $props()', PLACES[1][2]('let d = $derived(1);\nlet { x = d, y = [d] } = $props();\nconsole.log(() => [x, y]);'));
add('read-local', [LOCAL], 'reads of a derived declared in a function, in the function and in a nested one', PLACES[1][2]('function f() {\n\tlet v = $derived(1);\n\tconsole.log(v);\n\treturn () => v;\n}\nf();'));
add('read-instance-of-module', [LOCAL], 'a read in the instance script of a derived of the module script', '<script module>\n\tlet d = $derived(1);\n</script>\n\n<script>\n\tconsole.log(d);\n</script>');
/** Reads in the template: key, markup, description. @type {Array<[string, string, string]>} */
const TEMPLATE_READS = [
	['tag', '{d}', 'an expression tag'],
	['attribute', '<p title={d}>{@html d}</p>', 'an attribute and an HTML tag'],
	['blocks', '{#if d}{#key d}{#each [d] as x (x)}{x}{/each}{/key}{/if}', 'the expressions of blocks'],
	['const-tag', '{#if true}{@const x = d}{x}{/if}', 'a const tag'],
	['handler', '<button onclick={() => console.log(d)}>x</button>', 'a function of the template'],
	['handler-local', '<button onclick={() => { let v = $derived(d); console.log(v, d); }}>x</button>', 'a function of the template that declares a derived and reads it']
];
for (const [k, s, d] of TEMPLATE_READS) add(`read-template-${k}`, [LOCAL], `a read of a derived of the instance script in the template: ${d}`, `<script>\n\tlet d = $derived(1);\n</script>\n\n${s}`);

/** Reads of a derived of a declaration tag: key, markup, description. @type {Array<[string, string, string]>} */
const TAG_READS = [
	['same', '{let v = $derived(1)}{let e = [v]}{e}', 'a declaration tag of the same fragment'],
	['function', '{let v = $derived(1)}{let e = () => v}{e()}', 'a function in a declaration tag of the same fragment'],
	['derived', '{let v = $derived(1)}{let e = $derived(v)}{e}', 'the expression of a derived of the same fragment'],
	['expression', '{let v = $derived(1)}{v}', 'an expression tag'],
	['nested', '{let v = $derived(1)}{#if true}{let e = v}{e}{/if}', 'a declaration tag of a nested fragment'],
	['const-tag', '{let v = $derived(1)}{#if true}{@const e = v}{e}{/if}', 'a const tag, when the root fragment declares the derived'],
	['const-tag-nested', '{#if true}{let v = $derived(1)}{@const e = v}{e}{/if}', 'a const tag, when a nested fragment declares the derived'],
	['snippet', '{#snippet s()}{let v = $derived(1)}{let e = v}{e}{/snippet}{@render s()}', 'a declaration tag of the same fragment in a snippet']
];
for (const [k, s, d] of TAG_READS) add(`read-declared-${k}`, [LOCAL, 'decl.warn.referenced-locally'], `a read of a derived of a declaration tag: ${d}`, s);

/** The requirement tests of a case: a placement case checks the rule that its result shows. */
const specOf = (/** @type {string[]} */ spec, /** @type {string[]} */ codes) => spec.map((s) => (s === 'D' ? (codes.includes('state_invalid_placement') ? INVALID : VALID) : s));

// ---- the runtime cases -------------------------------------------------------------------------

/** mulberry32 @param {number} seed */
function rng(seed) {
	let a = seed >>> 0;
	return () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

/** A random component: states s0..., deriveds d0... that are sums, some assignable (`let`), and
 *  specifiers that export some of them, with writes, assignments and reads. @param {number} seed */
function program(seed) {
	const rand = rng(seed);
	const pick = (/** @type {number} */ k) => Math.floor(rand() * k);
	const src = [1, 2, 3].slice(0, 2 + pick(2));
	/** @type {any[]} */
	const der = [];
	for (let j = 0, n = 2 + pick(3); j < n; j++) {
		const pool = [...src.map((_, s) => ({ s })), ...der.map((_, d) => ({ d }))];
		const reads = pool.filter(() => pick(2) === 0);
		der.push({ base: 10 * (j + 1), reads: reads.length ? reads : [pool[pool.length - 1]] });
	}
	const lets = der.map(() => pick(2) === 0);
	const names = der.map((_, j) => (pick(2) === 0 ? `d${j}` : `value${j}`));
	/** @type {any[]} */
	const ops = [];
	for (let i = 0; i < 14; i++) {
		const x = pick(5);
		const assignable = der.map((_, j) => j).filter((j) => lets[j]);
		if (x < 2) ops.push({ set: [pick(src.length), pick(20)] });
		else if (x === 2 && assignable.length) ops.push({ assign: [assignable[pick(assignable.length)], 100 + pick(20)] });
		else ops.push({ read: names[pick(names.length)] });
	}
	for (const n of names) ops.push({ read: n });
	return { src, der, lets, names, ops };
}

/** The component of a program. @param {ReturnType<typeof program>} p */
function childSource(p) {
	const sig = (/** @type {any} */ r) => ('s' in r ? `s${r.s}` : `d${r.d}`);
	return [
		'<script>',
		...p.src.map((v, i) => `\tlet s${i} = $state(${v});`),
		...p.der.map((d, j) => `\t${p.lets[j] ? 'let' : 'const'} d${j} = $derived(${[d.base, ...d.reads.map(sig)].join(' + ')});`),
		`\texport { ${p.names.map((n, j) => (n === `d${j}` ? n : `d${j} as ${n}`)).join(', ')} };`,
		'\texport function set(i, v) {',
		...p.src.map((_, i) => `\t\tif (i === ${i}) s${i} = v;`),
		'\t}',
		'\texport function assign(j, v) {',
		...p.der.flatMap((_, j) => (p.lets[j] ? [`\t\tif (j === ${j}) d${j} = v;`] : [])),
		'\t}',
		'</script>',
		''
	].join('\n');
}

// ---- output ------------------------------------------------------------------------------------

const NOTE = (/** @type {string} */ lib) => `// Generated by tools/lean-packages/05-derived-effects-01.js from the Lean model
// (formal/lean/${lib}/Pkg05DerivedEffects01*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} */
const files = new Map();
let count = 0;
const names = new Set();
const outs = model('pkg-05-derived-effects-01', cases.map((c) => inputOf(c.file, c.source)));
/** @type {string[]} */
const leftOut = [];
cases.forEach((c, i) => {
	if (names.has(c.name)) throw new Error(`two cases have the name ${c.name}`);
	names.add(c.name);
	if (outs[i].error) throw new Error(`${c.name}: ${outs[i].error}`);
	const ds = /** @type {any[]} */ (outs[i].diagnostics);
	const errors = [...new Set(ds.filter((d) => d.severity === 'error').map((d) => d.code))];
	const warnings = ds.filter((d) => d.severity === 'warning').map((d) => d.code);
	if (errors.length > 1) return void leftOut.push(`${c.name}: ${errors.join(', ')}`);
	const kind = errors.length ? 'compile-error' : warnings.length ? 'compile-warning' : 'compile';
	const result = errors.length ? `,\n\terror: { code: ${JSON.stringify(errors[0])} }` : `,\n\twarnings: ${JSON.stringify(warnings)}`;
	files.set(`${c.name}/${c.file}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`${NOTE('SvelteStatic')}
export default defineTest({
	spec: ${JSON.stringify(specOf(c.spec, errors))},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: '${kind}'${result}
});
`
	);
	count++;
});

for (let seed = 1; seed <= 12; seed++) {
	const p = program(seed);
	const child = childSource(p);
	const env = [...p.src.map((_, i) => [`s${i}`, { s: i }]), ...p.der.map((_, j) => [`d${j}`, { d: j }])];
	const res = model('pkg-05-derived-effects-01-exports', { body: convert(child).component.scripts[0].body, env, src: p.src, der: p.der, ops: p.ops });
	if (res.error) throw new Error(res.error);
	const name = `value-${String(seed).padStart(2, '0')}`;
	// every second program is a child whose instance the parent holds in a bind:this binding
	const nested = seed % 2 === 0;
	if (nested) {
		files.set(`${name}/Child.svelte`, child);
		files.set(`${name}/main.svelte`, "<script>\n\timport Child from './Child.svelte';\n\tlet child = $state.raw();\n\texport function get() {\n\t\treturn child;\n\t}\n</script>\n\n<Child bind:this={child} />\n");
	} else files.set(`${name}/main.svelte`, child);
	files.set(
		`${name}/test.js`,
		`${NOTE('SvelteRender')}
/** Writes of the states (index, value), assignments to the deriveds, and reads of the exports. */
const ops = ${JSON.stringify(p.ops)};
/** What \`svelte-model pkg-05-derived-effects-01-exports\` gives for each read. */
const expected = ${JSON.stringify(res.reads)};
export default defineTest({
	spec: ${JSON.stringify([SPECIFIER])},
	description: ${JSON.stringify(`the exports of a component${nested ? ' instance held by bind:this' : ''} that are deriveds have their current values at each read, with no flush in between (generated from the Lean model; server rendering exposes no instance)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ instance, assert }) {
		const exports = ${nested ? 'instance.get()' : 'instance'};
		const observed = [];
		for (const o of ops) {
			if (o.set) exports.set(...o.set);
			else if (o.assign) exports.assign(...o.assign);
			else observed.push(exports[o.read]);
		}
		assert.deepEqual(observed, expected);
	}
});
`
	);
	count++;
}

/** The files under a directory, relative to it. @param {string} dir @returns {string[]} */
const list = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((x) => x.isFile()).map((x) => path.relative(dir, path.join(x.parentPath, x.name))) : []);

if (check) {
	const problems = [];
	const present = new Set(list(OUT));
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length > 0) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${count} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`wrote ${count} tests to ${path.relative(ROOT, OUT)}`);
	if (leftOut.length) console.log(`left out (errors of several codes):\n${leftOut.join('\n')}`);
}
