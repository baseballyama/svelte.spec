#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-04-state-02) for the placement of `$state`
 * and `$state.raw` (sec-state-placement), the positions of `$state.snapshot` and `$state.eager`
 * (sec-state-snapshot, sec-state-eager) and the exports of state variables (sec-state-exports) from
 * the Lean model: `svelte-model pkg-04-state-02` (formal/lean/SvelteStatic/Pkg04State02*.lean), the
 * definition that the theorems of the package are about:
 *
 * - place-*: `$state` and `$state.raw` at positions of a Svelte module, of both scripts and of the
 *   template of a component (state.placement.valid, state.placement.invalid,
 *   state.placement.const-tag);
 * - optional-*: `$state?.()` and `$state.raw?.()` (state.placement.optional-call);
 * - ctor-*: assignments to a member of `this` in a constructor that are not the expression of an
 *   expression statement of its body (state.placement.constructor-return);
 * - any-*: `$state.snapshot` and `$state.eager`, optional or not, at the same positions
 *   (state.snapshot.anywhere, state.eager.anywhere);
 * - ts-*: TypeScript-only syntax around the calls (sec-state-placement: "after removal of
 *   TypeScript-only syntax");
 * - export-*: each form of export with each kind of reassignment, and with none
 *   (state.export.reassigned, state.export.reassigned-specifier, state.export.module-script,
 *   state.export.instance-script, state.export.not-reassigned).
 *
 * The syntax trees are those of `svelte/compiler` `parse`: only the parser is taken from the
 * reference, and the diagnostics are those of the model. A program with errors of several codes is
 * left out, because which one is reported is implementation-defined (for example an exported
 * constant that is assigned, sec-annex-e-04-state). The compile warnings are not compared: those
 * about state variables are not in this model.
 *
 * Not generated, because of defects of the reference:
 * - a constructor assignment that is the direct child of another statement of the constructor body
 *   (`return this.x = $state(0);`, NOTE of sec-state-placement);
 * - an export specifier or default export before the declaration of a reassigned state variable in a
 *   Svelte module or a module script (accepted);
 * - an export specifier of the instance script before the exported declaration of the same variable
 *   (rejected);
 * - `$state` or `$state.raw` in a default value or a computed key of the pattern of an each block or
 *   of a then or catch clause (`{#each xs as { x = $state(0) }}`, accepted, because the analysis does
 *   not visit these patterns). For the same reason server rendering keeps a call of `$state.snapshot`
 *   or `$state.eager` in the pattern of an each block as it is, which throws when it runs; the
 *   any-*-each-default tests check only that the component compiles.
 * All but the first are reported by the package. Svelte modules with TypeScript are not generated:
 * the harness removes the types before it calls the compiler.
 *
 *   node tools/lean-packages/04-state-02.js [--check]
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
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-04-state-02');
const check = process.argv.includes('--check');

/** Runs a command of the model on an array of inputs. @param {string} cmd @param {any} input */
const model = (cmd, input) => JSON.parse(execFileSync(MODEL, [cmd], { input: JSON.stringify(input), maxBuffer: 1 << 28 }).toString());

// ---- the syntax trees (as tools/lean-packages/05-derived-effects-01.js) --------------------------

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
	if (KEEP.has(o.type)) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.expression ?? o.declaration };
	if (o.type === 'ExportNamedDeclaration' && o.declaration) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.declaration };
	return o;
}

/** Removes the prefix of `mark`. @param {any} t @returns {any} */
const unmark = (t) => JSON.parse(JSON.stringify(t).replaceAll('"type":"Keep:', '"type":"'));

const TEMPLATE = /^(Root|Fragment|Text|Comment|.*Tag|.*Block|Attribute|SpreadAttribute|.*Directive|RegularElement|Component|Svelte[A-Z].*|SlotElement|TitleElement)$/;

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
		for (const k of Object.keys(n)) {
			if (['metadata', 'module', 'instance', 'css', 'options', 'comments', 'loc'].includes(k)) continue;
			// the name of a snippet block is in the abstract syntax
			if (n.type === 'SnippetBlock' && k === 'expression') continue;
			visit(n[k]);
		}
	};
	visit(ast.fragment);
	if (ast.options) visit(ast.options.attributes);
	return trees;
}

/** The input of the model for a file. @param {string} file @param {string} source */
function inputOf(file, source) {
	if (file.endsWith('.svelte')) return { component: convert(source).component, trees: treesOf(source) };
	return { roots: treesOf(`<script module>${source}</script>`) };
}

// ---- the cases ---------------------------------------------------------------------------------

const VALID = 'state.placement.valid';
const INVALID = 'state.placement.invalid';
const CONST_TAG = 'state.placement.const-tag';
const OPTIONAL = 'state.placement.optional-call';
const CTOR = 'state.placement.constructor-return';
const SNAPSHOT = 'state.snapshot.anywhere';
const EAGER = 'state.eager.anywhere';
const REASSIGNED = 'state.export.reassigned';
const SPECIFIER = 'state.export.reassigned-specifier';
const MODULE = 'state.export.module-script';
const INSTANCE = 'state.export.instance-script';
const NOT = 'state.export.not-reassigned';

/** @type {Array<{ name: string, spec: string[], description: string, file: string, source: string }>} */
const cases = [];
const add = (/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {string} */ source, file = 'main.svelte') =>
	cases.push({ name, spec, description, file, source: source.endsWith('\n') ? source : source + '\n' });

const indent = (/** @type {string} */ s) => s.replace(/^(?=.)/gm, '\t');
const instance = (/** @type {string} */ s) => `<script>\n${indent(s)}\n</script>`;
/** The places of a statement: key, file, wrapper, description. @type {Array<[string, string, (s: string) => string, string]>} */
const PLACES = [
	['module', 'main.svelte.js', (s) => s, 'a Svelte module'],
	['instance', 'main.svelte', instance, 'the instance script'],
	['module-script', 'main.svelte', (s) => `<script module>\n${indent(s)}\n</script>`, 'the module script of a component']
];
const cls = (/** @type {string} */ body) => `class C {\n${indent(body)}\n}\nnew C();`;
const ctor = (/** @type {string} */ body) => cls(`constructor() {\n${indent(body)}\n}`);

/** Positions: key, source with R for the call, description. @type {Array<[string, string, string]>} */
const POSITIONS = [
	['let', 'let x = R;', 'the initializer of a let declaration'],
	['const', 'const x = R;', 'the initializer of a const declaration'],
	['var', 'var x = R;', 'the initializer of a var declaration'],
	['second', 'let x = 1,\n\ty = R;', 'the initializer of a second declarator'],
	['pattern', 'let { a, b: [c = 1, ...r] } = R;', 'the initializer of an object pattern'],
	['array-pattern', 'let [a, { b }] = R;', 'the initializer of an array pattern'],
	['fn', 'function f() {\n\tlet x = R;\n}\nf();', 'the initializer of a declaration in a nested function'],
	['arrow-fn', 'const f = () => {\n\tif (Math.random() > 0.5) {\n\t\tconst x = R;\n\t}\n};\nf();', 'the initializer of a declaration in a block of an arrow function'],
	['block', '{\n\tlet x = R;\n}', 'the initializer of a declaration in a block'],
	['static-block', cls('static {\n\tlet x = R;\n}'), 'the initializer of a declaration in a class static block'],
	['for', 'for (let i = R; i.n < 1; ) {}', 'the initializer of a for statement'],
	['switch', 'switch (1) {\n\tcase 1:\n\t\tlet x = R;\n}', 'the initializer of a declaration in a switch statement'],
	['statement', 'R;', 'an expression statement'],
	['argument', 'console.log(R);', 'an argument'],
	['new-argument', 'new Set(R);', 'an argument of a new expression'],
	['sequence', '(0, R);', 'an operand of a sequence expression'],
	['conditional', 'let x = Math.random() > 0.5 ? R : 1;', 'an operand of a conditional expression'],
	['logical', 'let x = null ?? R;', 'an operand of a logical expression'],
	['unary', 'let x = !R;', 'the operand of a unary expression'],
	['property', 'let x = { a: R };', 'a property value'],
	['element', 'let x = [R];', 'an element of an array literal'],
	['spread', 'let x = { ...R };', 'the argument of a spread'],
	['template-literal', 'let x = `${R}`;', 'an expression of a template literal'],
	['member', 'let x = R.y;', 'the object of a member access'],
	['parenthesized', 'let x = (R);', 'a parenthesized initializer'],
	['assign', 'let x;\nx = R;\nconsole.log(() => x);', 'the right operand of an assignment to a variable'],
	['assign-member', 'const o = {};\no.x = R;', 'the right operand of an assignment to a property'],
	['default', 'let { x = R } = {};', 'a destructuring default'],
	['parameter', 'function f(a = R) {\n\treturn a;\n}\nf();', 'the default value of a parameter'],
	['return', 'function f() {\n\treturn R;\n}\nf();', 'the argument of a return statement'],
	['arrow', 'const f = () => R;\nf();', 'the expression body of an arrow function'],
	['if', 'if (R) {\n\tconsole.log(1);\n}', 'the test of an if statement'],
	['for-of', 'for (const x of [R]) console.log(x);', 'an element of the right side of a for...of statement'],
	['for-of-right', 'for (const x of R) console.log(x);', 'the right side of a for...of statement'],
	['for-in-right', 'for (const x in R) console.log(x);', 'the right side of a for...in statement'],
	['for-test', 'for (let i = 0; R; ) break;', 'the test of a for statement'],
	['computed-key', 'const o = {};\nconsole.log(o[R]);', 'the property of a computed member access'],
	['tagged-template', 'String.raw`${R}`;', 'an expression of a tagged template'],
	['await', 'async function f() {\n\tawait R;\n}\nf();', 'the operand of an await expression'],
	['yield', 'function* f() {\n\tyield R;\n}\nf();', 'the operand of a yield expression'],
	['throw', 'function f() {\n\tthrow R;\n}\nconsole.log(f);', 'the argument of a throw statement'],
	['extends', 'function f() {\n\tclass C extends R {}\n}\nconsole.log(f);', 'the superclass of a class'],
	['label', 'l: {\n\tlet x = R;\n}', 'the initializer of a declaration in a labeled block'],
	['try', 'try {\n\tlet x = R;\n} catch (e) {\n\tlet y = R;\n}', 'the initializers of declarations in the blocks of a try statement'],
	['getter', 'const o = {\n\tget a() {\n\t\tlet x = R;\n\t\treturn x;\n\t}\n};\nconsole.log(o);', 'the initializer of a declaration in a getter'],
	['field', cls('x = R;'), 'the value of a public class field'],
	['field-arrow', cls('x = () => {\n\tlet y = R;\n\treturn y;\n};'), 'the initializer of a declaration in a function of a class field'],
	['field-nested', cls('x = [R];'), 'an element of an array in a class field'],
	['field-private', cls('#x = R;\nget x() {\n\treturn this.#x;\n}'), 'the value of a private class field'],
	['field-static', cls('static x = R;'), 'the value of a static class field'],
	['field-computed', cls("['x'] = R;"), 'the value of a computed class field'],
	['field-key', cls('[R] = 1;'), 'the key of a computed class field'],
	['ctor', ctor('this.x = R;'), 'an assignment to this.x in a constructor'],
	['ctor-private', cls('#x;\nconstructor() {\n\tthis.#x = R;\n}\nget x() {\n\treturn this.#x;\n}'), 'an assignment to this.#x in a constructor'],
	['ctor-literal', ctor("this['x'] = R;\nthis[0] = R;"), 'assignments to literal keys of this in a constructor'],
	['ctor-template', ctor('this[`x`] = R;'), 'an assignment to a template literal key of this in a constructor'],
	['ctor-operator', ctor('this.x ??= R;'), 'a compound assignment to this.x in a constructor'],
	['ctor-other', ctor('const o = {};\no.x = R;'), 'an assignment to a property of another object in a constructor'],
	['ctor-deep', ctor('this.x = {};\nthis.x.y = R;'), 'an assignment to this.x.y in a constructor'],
	['method', cls('m() {\n\tthis.x = R;\n}'), 'an assignment to this.x in a method'],
	['function-this', 'function f() {\n\tthis.x = R;\n}\nnew f();', 'an assignment to this.x in a function']
];
/** Constructor assignments that are not a statement of the body: key, source, description.
 *  @type {Array<[string, string, string]>} */
const CTORS = [
	['sequence', ctor('this.x = R, (this.y = 1);'), 'an operand of a sequence expression'],
	['argument', ctor('console.log((this.x = R));'), 'an argument'],
	['initializer', ctor('const y = (this.x = R);'), 'an initializer'],
	['chained', ctor('this.y = this.x = R;'), 'the value of another assignment'],
	['member', ctor('(this.x = R).y;'), 'the object of a member access'],
	['logical', ctor('true && (this.x = R);'), 'an operand of a logical expression'],
	['block', ctor('{\n\tthis.x = R;\n}'), 'a statement of a block'],
	['if', ctor('if (true) {\n\tthis.x = R;\n}'), 'a statement of a branch'],
	['return-nested', ctor('if (true) {\n\treturn (this.x = R);\n}'), 'the argument of a nested return statement'],
	['arrow', ctor('const g = () => {\n\tthis.x = R;\n};\ng();'), 'a statement of an arrow function'],
	['arrow-expression', ctor('const g = () => (this.x = R);\ng();'), 'the expression body of an arrow function']
];
/** Positions in the template: key, markup, description. @type {Array<[string, string, string]>} */
const TAGS = [
	['tag', '{R}', 'an expression tag'],
	['tag-argument', '{String(R)}', 'an argument in an expression tag'],
	['nested-tag', '{#each [1] as i}<p>{#if i}{R}{/if}</p>{/each}', 'an expression tag in nested blocks'],
	['html', '{@html R}', 'an HTML tag'],
	['attribute', '<p title={R}>x</p>', 'an attribute value'],
	['attribute-text', '<p title="a {R} b">x</p>', 'an attribute value with text'],
	['spread-attribute', '<p {...R}>x</p>', 'a spread attribute'],
	['class-directive', '<p class:a={R}>x</p>', 'a class directive'],
	['style-directive', '<p style:color={R}>x</p>', 'a style directive'],
	['const-tag', '{#if true}{@const x = R}{x}{/if}', 'the initializer of a const tag'],
	['const-tag-pattern', '{#if true}{@const { x } = R}{x}{/if}', 'the initializer of a const tag with a pattern'],
	['const-tag-argument', '{#if true}{@const x = [R]}{x}{/if}', 'an element of an array in a const tag'],
	['const-tag-function', '{#if true}{@const f = () => { let x = R; return x; }}{f()}{/if}', 'the initializer of a declaration in a function of a const tag'],
	['declaration-tag', '{const x = R}', 'the initializer of a declaration tag'],
	['declaration-tag-let', '{#if true}{let { x } = R}{x}{/if}', 'the initializer of a declaration tag with a pattern'],
	['if', '{#if R}x{/if}', 'the test of an if block'],
	['each', '{#each [R] as x}{x}{/each}', 'the expression of an each block'],
	['key', '{#key R}x{/key}', 'the expression of a key block'],
	['await', '{#await R then v}{v}{/await}', 'the expression of an await block'],
	['handler', '<button onclick={() => { R; }}>x</button>', 'an expression statement in a function of the template'],
	['handler-arrow', '<button onclick={() => R}>x</button>', 'the expression body of a function of the template'],
	['handler-let', '<button onclick={() => { let x = R; }}>x</button>', 'the initializer of a declaration in a function of the template'],
	['snippet', '{#snippet s(a = R)}{a}{/snippet}{@render s()}', 'the default value of a snippet parameter'],
	['style-attribute', '<p style="color: {R}">x</p>', 'an expression of a style attribute'],
	['boundary', '<svelte:boundary failed={R}>x</svelte:boundary>', 'an attribute of a svelte:boundary element'],
	['svelte-element', '<svelte:element this={R}>x</svelte:element>', 'the tag name of a svelte:element element'],
	['use', '<p use:Object={R}>x</p>', 'the argument of an action'],
	['attach', '<p {@attach R}>x</p>', 'the expression of an attach tag'],
	['each-key', '{#each [1] as x (R)}{x}{/each}', 'the key of an each block'],
	['transition', '<p transition:Object={R}>x</p>', 'the parameters of a transition'],
	['animate', '{#each [1] as x (x)}<p animate:Object={R}>x</p>{/each}', 'the parameters of an animation'],
	['component-prop', '{#snippet C(p)}{p}{/snippet}{#if false}<C.D a={R} b="{R}" {...R}>{R}</C.D>{/if}', 'the props and the children of a component'],
	['title', '<svelte:head><title>{R}</title></svelte:head>', 'the content of a title element'],
	['textarea', '<textarea>{R}</textarea>', 'the content of a textarea element'],
	['window', '<svelte:window onclick={R} />', 'an attribute of svelte:window'],
	['else', '{#each [] as x}{x}{:else}{#key 1}{R}{/key}{/each}', 'an expression tag in the else branch of an each block'],
	['await-then', '{#await 1}{R}{:then v}{v}{R}{:catch e}{e}{R}{/await}', 'expression tags in the branches of an await block'],
	['each-default', '{#each [{}] as { x = R }}{x}{/each}', 'a default value of the context of an each block'],
	['else-if', '{#if false}{:else if R}x{/if}', 'the test of an else-if branch'],
	['bind-getter', '<input bind:value={() => R, () => {}} />', 'the body of the getter of a bind: directive'],
	['render', '{#snippet s(a)}{a}{/snippet}{@render s(R)}', 'an argument of a render tag']
];

/** The runes: key, callee, argument, requirement or null for a placement. @type {Array<[string, string, string, string | null]>} */
const RUNES = [
	['state', '$state', '{ n: 1 }', null],
	['raw', '$state.raw', '{ n: 1 }', null],
	['snapshot', '$state.snapshot', '{ n: 1 }', SNAPSHOT],
	['eager', '$state.eager', '{ n: 1 }', EAGER]
];
for (const [k, callee, arg, any] of RUNES) {
	const call = `${callee}(${arg})`;
	const name = any ? `any-${k}` : `place-${k}`;
	for (const [pk, tpl, d] of POSITIONS)
		for (const [qk, file, wrap, qd] of k === 'state' ? PLACES : PLACES.slice(0, 2)) add(`${name}-${pk}-${qk}`, [any ?? 'P'], `${callee} as ${d} in ${qd}`, wrap(tpl.replaceAll('R', call)), file);
	for (const [pk, tpl, d] of TAGS) if (any || pk !== 'each-default') add(`${name}-${pk}`, [any ?? (/^const-tag(-pattern)?$/.test(pk) ? CONST_TAG : 'P')], `${callee} as ${d}`, tpl.replaceAll('R', call));
	for (const [pk, tpl, d] of CTORS)
		for (const [qk, file, wrap, qd] of any ? PLACES.slice(1, 2) : PLACES.slice(0, 2))
			add(`${any ? name : `ctor-${k}`}-${any ? 'ctor-' : ''}${pk}-${qk}`, [any ?? CTOR], `${callee} assigned to this.x in a constructor, where the assignment is ${d}, in ${qd}`, wrap(tpl.replaceAll('R', call)), file);
	// optional calls
	const opt = `${callee}?.(${arg})`;
	for (const [pk, tpl, d] of [...POSITIONS, ...TAGS].filter(([x]) => ['let', 'const', 'pattern', 'fn', 'static-block', 'statement', 'argument', 'member', 'field', 'ctor', 'tag', 'attribute', 'const-tag', 'declaration-tag', 'handler-let'].includes(x))) {
		const places = TAGS.some(([x]) => x === pk) ? [['template', 'main.svelte', (/** @type {string} */ s) => s, 'the template']] : any ? PLACES.slice(1, 2) : PLACES;
		for (const [qk, file, wrap, qd] of /** @type {typeof PLACES} */ (places)) add(any ? `${name}-optional-${pk}-${qk}` : `optional-${k}-${pk}-${qk}`, [any ?? OPTIONAL], `the optional call ${callee}?.() as ${d} in ${qd}`, wrap(tpl.replaceAll('R', opt)), file);
	}
	if (!any) {
		add(`place-${k}-no-argument`, [VALID], `${callee} without an argument`, instance(`let x = ${callee}();`));
		add(`optional-${k}-no-argument`, [OPTIONAL], `the optional call ${callee}?.() without an argument`, instance(`let x = ${callee}?.();`));
	}
	// TypeScript wrappers
	for (const [wk, w, wd] of [
		['non-null', 'R!', 'a non-null assertion'],
		['as', '(R as any)', 'an as expression'],
		['nested', '((R as unknown)! satisfies any)', 'nested TypeScript wrappers']
	])
		for (const [pk, tpl, d] of [
			['let', 'let x = W;', 'the initializer of a declaration'],
			['field', 'class C {\n\tx = W;\n}\nnew C();', 'the value of a class field'],
			['argument', 'console.log(W);', 'an argument']
		])
			add(`ts-${k}-${wk}-${pk}`, [any ?? 'P'], `${wd} around ${callee} as ${d}`, `<script lang="ts">\n${indent(tpl.replace('W', w.replace('R', call)))}\n</script>`);
}
add('place-state-shadowed', [VALID], 'a call of a parameter named $state is not a rune call', instance('function f($state) {\n\treturn $state(0);\n}\nf((x) => x);'));

/** Exports of x: key, declaration, export, description. @type {Array<[string, string, string, string]>} */
const EXPORTS = [
	['let', 'export let x = R;', '', 'export let'],
	['var', 'export var x = R;', '', 'export var'],
	['pattern', 'export var { a: [x], ...r } = $state({ a: [1] });', '', 'export var with a pattern'],
	['second', 'export var y = 1,\n\tx = R;', '', 'the second declarator of export var'],
	['specifier', 'let x = R;', 'export { x };', 'an export specifier'],
	['specifier-as', 'let x = R;', 'export { x as y };', 'a renamed export specifier'],
	['specifier-pattern', 'let { x } = $state({ x: 1 });', 'export { x as y };', 'a renamed export specifier of a destructured variable'],
	['default', 'let x = R;', 'export default x;', 'a default export'],
	['specifier-default', 'let x = R;', 'export { x as default };', 'an export specifier with the exported name default']
];
/** What is done to x: key, statements, whether x is reassigned, description. @type {Array<[string, string, string]>} */
const WRITES = [
	['none', '', 'never assigned'],
	['property', 'export function set() {\n\tx.n = 2;\n\tx.n++;\n\t[x.n] = [3];\n}', 'whose properties are assigned'],
	['shadowed', 'export function set(x) {\n\tx = 2;\n\tx++;\n}', 'of which only a parameter with the same name is assigned'],
	['assign', 'x = 2;', 'assigned at the top level'],
	['function', 'export function set() {\n\tx = 2;\n}', 'assigned in a function'],
	['update', 'export function set() {\n\tx++;\n}', 'updated in a function'],
	['compound', 'export const set = () => {\n\tx += 2;\n};', 'with a compound assignment in an arrow function'],
	['array', 'export function set() {\n\t[x] = [2];\n}', 'assigned by an array pattern'],
	['object', 'export function set() {\n\t({ a: { b: x } } = { a: { b: 2 } });\n}', 'assigned by an object pattern'],
	['rest', 'export function set() {\n\t[...x] = [2];\n}', 'assigned by a rest element'],
	['bigger-pattern', 'export function set() {\n\tlet o = {};\n\t[{ a: [o.x, ...[x]] }, o.y] = [{ a: [1, 2] }, 3];\n}', 'assigned by an element of a rest element of a nested pattern'],
	['decrement', '{\n\tclass C {\n\t\tm() {\n\t\t\treturn () => --x;\n\t\t}\n\t}\n}', 'updated in an arrow function in a method in a block'],
	['logical', 'export function set() {\n\tif (true) {\n\t\tx ??= 2;\n\t}\n}', 'with a logical assignment in a function'],
	['shadowed-local', 'export function set() {\n\tlet x = 1;\n\t{\n\t\tx = 2;\n\t}\n\t[x] = [3];\n}', 'of which only a local variable with the same name is assigned'],
	['shadowed-hoisted', 'export function set() {\n\tx = 1;\n\tif (x) {\n\t\tvar x = 2;\n\t}\n}', 'of which only a hoisted var with the same name is assigned'],
	['pattern-key', 'export function set() {\n\tlet y;\n\t({ x: y, [x.n]: y } = { x: 1 });\n}', 'whose name is only a key in an assignment pattern'],
	['pattern-default', 'export function set() {\n\t[x = 1] = [2];\n}', 'assigned by an element with a default']
];
/** The requirements of an export. @param {string} form @param {string} place @param {string} write */
const exportSpec = (form, place, write) => {
	const kept = ['none', 'property', 'shadowed', 'shadowed-local', 'shadowed-hoisted', 'pattern-key'].includes(write);
	const by_name = /^(specifier|default)/.test(form);
	const spec = [];
	if (kept) spec.push(NOT);
	if (place === 'module-script') spec.push(MODULE);
	else if (place === 'instance') spec.push(INSTANCE);
	if (!kept && by_name && place !== 'instance') spec.push(SPECIFIER);
	if (!kept && !by_name && place === 'module') spec.push(REASSIGNED);
	return spec;
};
for (const [k, decl, exp, d] of EXPORTS)
	for (const [wk, write, wd] of WRITES)
		for (const [pk, file, wrap, pd] of PLACES) {
			// the default exports of component scripts, and export let in runes mode, are other rules
			if (pk !== 'module' && k.includes('default')) continue;
			if (pk === 'instance' && k === 'let') continue;
			if (/pattern|second/.test(k) && !['none', 'function', 'property'].includes(wk)) continue;
			add(`export-${k}-${wk}-${pk}`, exportSpec(k, pk, wk), `${d} of a state variable ${wd}, in ${pd}`, wrap([decl.replace('R', '$state({ n: 1 })'), write, exp].filter(Boolean).join('\n')), file);
		}
for (const [wk, write, wd] of WRITES.filter(([w]) => ['none', 'property', 'function', 'update'].includes(w)))
	for (const [pk, file, wrap, pd] of PLACES)
		for (const [vk, init, vd] of [['raw', '$state.raw({ n: 1 })', 'raw state variable'], ['primitive', '$state(0)', 'state variable with a primitive value'], ['plain', '{ n: 1 }', 'variable that is not state']]) {
			if (vk === 'primitive' && wk === 'property') continue;
			for (const [k, decl, exp, d] of EXPORTS.filter(([x]) => x === 'var' || x === 'specifier'))
				add(`export-${k}-${vk}-${wk}-${pk}`, exportSpec(k, pk, vk === 'plain' ? 'none' : wk), `${d} of a ${vd} ${wd}, in ${pd}`, wrap([decl.replace('R', init), write, exp].filter(Boolean).join('\n')), file);
		}
/** Writes of the exported variable of a script elsewhere in the component: key, script, markup, description.
 *  @type {Array<[string, string, string, string]>} */
const ELSEWHERE = [
	['template', '', '<button onclick={() => (x = 2)}>x</button>', 'assigned in a function of the template'],
	['template-update', '', '<button onclick={() => x++}>x</button>', 'updated in a function of the template'],
	['template-nested', '', '{#each [1] as i}{#if i}<button onclick={() => (x = i)}>x</button>{/if}{/each}', 'assigned in nested blocks of the template'],
	['template-shadowed', '', '{#each [{ n: 1 }] as x}<button onclick={() => x.n++}>{x.n}</button>{/each}<button onclick={(x) => (x = 2)}>x</button>', 'of which only parameters and each items with the same name are assigned'],
	['template-property', '', '<button onclick={() => x.n++}>{x.n}</button>', 'whose property is updated in the template'],
	['bind', '', '<input bind:value={x} />', 'bound by a bind: directive'],
	['bind-property', '', '<input bind:value={x.n} />', 'whose property is bound by a bind: directive'],
	['bind-nested', '', '{#if true}<p><input bind:value={x} /></p>{/if}', 'bound by a bind: directive in a block'],
	['bind-this', '', '<p bind:this={x}></p>', 'bound by a bind:this directive'],
	['bind-window', '', '<svelte:window bind:scrollY={x} />', 'bound by a bind: directive of svelte:window'],
	['bind-functions', '', '<input bind:value={() => 1, (v) => (x = v)} />', 'assigned in the setter of a bind: directive'],
	['bind-details', '', '<details bind:open={x}></details>', 'bound by a bind: directive of another element'],
	['bind-shadowed', '', '{#each [{ n: 1 }] as { x }}<input bind:value={x.n} />{/each}', 'of which only an each item with the same name is bound'],
	['template-pattern', '', '<button onclick={() => ([x] = [2])}>x</button>', 'assigned by an array pattern in the template'],
	['snippet', '', '{#snippet s(y)}<button onclick={() => (x = y)}>x</button>{/snippet}{@render s(1)}', 'assigned in a snippet'],
	['snippet-shadowed', '', '{#snippet s(x)}{x.n}<button onclick={() => (x.n = 1)}>x</button>{/snippet}{@render s({ n: 1 })}', 'of which only a property of a snippet parameter with the same name is assigned'],
	['read', 'console.log(() => x);', '{x.n}', 'that is only read']
];
for (const [k, script, markup, d] of ELSEWHERE) {
	add(`export-elsewhere-${k}-instance`, [INSTANCE], `an exported state variable of the instance script ${d}`, `${instance(['export var x = $state({ n: 1 });', script].filter(Boolean).join('\n'))}\n\n${markup}`);
	for (const [ek, decl, exp] of [['declaration', 'export let x = $state({ n: 1 });', ''], ['specifier', 'let x = $state({ n: 1 });', 'export { x as y };']])
		add(`export-elsewhere-${k}-module-${ek}`, ek === 'specifier' ? [MODULE, SPECIFIER] : [MODULE], `a state variable of the module script, exported by ${ek === 'specifier' ? 'a renamed specifier' : 'its declaration'}, ${d}`, `<script module>\n${indent([decl, exp].filter(Boolean).join('\n'))}\n</script>\n\n${script ? `${instance(script)}\n\n` : ''}${markup}`);
	add(`export-elsewhere-${k}-instance-specifier`, [INSTANCE], `a state variable of the instance script exported by a specifier and ${d}`, `${instance(['let x = $state({ n: 1 });', script, 'export { x as y };'].filter(Boolean).join('\n'))}\n\n${markup}`);
}
// a shorthand bind: directive names the variable itself
add('export-elsewhere-shorthand-instance', [INSTANCE], 'an exported state variable of the instance script bound by a shorthand bind: directive', '<script>\n\texport var open = $state(false);\n</script>\n\n<details bind:open></details>');
// the targets of assignments with TypeScript-only syntax
for (const [k, write, d] of [
	['as', '(x as any) = 2;', 'an as expression'],
	['non-null', 'x! = 2;', 'a non-null assertion'],
	['update', 'x!++;', 'a non-null assertion in an update expression'],
	['satisfies', '(x satisfies any) = 2;', 'a satisfies expression'],
	['property', '(x as any).n = 2;', 'an as expression whose property is assigned']
])
	for (const [pk, open, spec, fn] of [['instance', '<script lang="ts">', INSTANCE, 'function'], ['module-script', '<script module lang="ts">', MODULE, 'export function']])
		add(`export-ts-${k}-${pk}`, k === 'property' ? [NOT, spec] : [spec], `an exported state variable and an assignment to ${d}, in the ${pk === 'instance' ? 'instance' : 'module'} script`, `${open}\n\texport var x = $state({ n: 1 });\n\t${fn} set() {\n\t\t${write}\n\t}\n</script>\n\n<button onclick={set}>x</button>`);
add('export-elsewhere-instance-script-module', [MODULE], 'a state variable of the module script, exported and assigned in the instance script', '<script module>\n\texport let x = $state(0);\n</script>\n\n<script>\n\tx = 1;\n</script>');
add('export-instance-declaration-and-specifier', [INSTANCE, NOT], 'a state variable that is exported by its declaration and then by a specifier, and never assigned', instance('export const x = $state({});\nexport { x as y };'));
add('export-const-object-instance', [INSTANCE, NOT], 'export const of a state proxy whose property is assigned', instance('export const x = $state({ n: 1 });\nx.n = 2;'));
add('export-const-object-module', [NOT], 'export const of a state proxy whose property is assigned', 'export const x = $state({ n: 1 });\nx.n = 2;', 'main.svelte.js');

/** A placement case checks the rule that its result shows. @param {string[]} spec @param {string[]} codes */
const specOf = (spec, codes) => [...new Set(spec.map((s) => (s === 'P' ? (codes.includes('state_invalid_placement') ? INVALID : VALID) : s)))];

// ---- output ------------------------------------------------------------------------------------

/** @type {Map<string, string>} */
const files = new Map();
let count = 0;
const names = new Set();
const outs = model('pkg-04-state-02', cases.map((c) => inputOf(c.file, c.source)));
/** @type {string[]} */
const leftOut = [];
cases.forEach((c, i) => {
	if (names.has(c.name)) throw new Error(`two cases have the name ${c.name}`);
	names.add(c.name);
	if (outs[i].error) throw new Error(`${c.name}: ${outs[i].error}\n${c.source}`);
	const errors = [...new Set(/** @type {any[]} */ (outs[i].diagnostics).filter((d) => d.severity === 'error').map((d) => d.code))];
	if (errors.length > 1) return void leftOut.push(`${c.name}: ${errors.join(', ')}`);
	files.set(`${c.name}/${c.file}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/04-state-02.js from the Lean model
// (formal/lean/SvelteStatic/Pkg04State02*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(specOf(c.spec, errors))},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: '${errors.length ? 'compile-error' : 'compile'}'${errors.length ? `,\n\terror: { code: ${JSON.stringify(errors[0])} }` : ''}
});
`
	);
	count++;
});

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
