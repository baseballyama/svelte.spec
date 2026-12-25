#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-01-source-text-04) for Svelte modules
 * (sec-svelte-modules) from three commands of `svelte-model`:
 *
 * - `module-source` (formal/lean/SvelteStatic/Pkg01SourceText04*.lean): the early phase of a module,
 *   from its source text, the answers of an ECMAScript parser and the compile options to an error or
 *   the diagnostics. The command also evaluates the hypotheses and the statements of the theorems on
 *   the input; the script fails if one of them is false for a generated case.
 * - `module-labels` (formal/lean/SvelteReactivity/Pkg01SourceText04Labels.lean): the output of a module
 *   with labelled statements, of a component that imports it, and of later changes of its state.
 * - `module-await` (formal/lean/SvelteReactivity/Pkg01SourceText04Await.lean): the output of a module with
 *   top-level `await`s and of the module that imports it, in each turn of the microtask queue.
 *
 * Test names:
 * - syntax-*: texts that are, or are not, an ECMAScript *Module*;
 * - derived-*, state-*, default-*: the three forms of an export (exported variable declaration,
 *   specifier, `export default` of an identifier) of deriveds and state variables;
 * - dollar-*, store-*, import-*: names that start with `$`, and imports;
 * - runes-*: rune names in modules with component options;
 * - await-*, label-*: top-level `await`, and statements labelled `$`;
 * - run-*: the evaluation of modules.
 *
 * Not generated, because the reference deviates: an export specifier or `export default` before the
 * declaration that it names (sec-annex-f-export-before-declaration), and a specifier with a `from`
 * clause that has the name of a derived or a reassigned state (sec-annex-f-reexport).
 *
 * Not generated either: a state that only the head of a `for`-`in` or `for`-`of` statement assigns, which
 * is implementation-defined for `state_invalid_export` (sec-annex-e-04-state).
 *
 * The harness passes only `experimental` and `rootDir` of the compile options of a test to
 * `compileModule`. So the script itself also compiles every case with the reference implementation
 * and all its options, and fails if the error code or the warnings are not those of the model;
 * a case with `only` has no test, because the harness cannot run it.
 *
 *   node tools/lean-packages/01-source-text-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { compileModule } from 'svelte/compiler';
import { BIN } from '../lean-syntax/front.js';
import { optValue } from '../lean-check/codes.js';
import { cpMap, esConverter, moduleInput } from '../lean-check/es.js';
import { moduleSideTable } from '../lean-check/unified.js';
import { JSParser, TSParser } from '../../grammar/reference.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-01-source-text-04';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/** @typedef {{ name: string, spec: string[], description: string, code: string, options?: any, only?: boolean }} Case */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string | string[]} ids @param {string} description @param {string} code @param {any} [options] @param {boolean} [only] */
const add = (name, ids, description, code, options, only) => cases.push({ name, spec: [ids].flat().map((i) => `source.module.${i}`), description, code, options, only });

// ---- the source text ---------------------------------------------------------------------------
const JS = 'javascript';
const NO_TS = 'no-typescript';
add('syntax-markup', JS, 'Markup after the statements of a module', 'export const a = 1;\n\n<p>text</p>');
add('syntax-script-element', JS, 'A script element is no ECMAScript', '<script>\n\tconst a = 1;\n</script>');
add('syntax-undeclared-export', JS, 'export of an undeclared name', 'const a = 1;\nexport { a, b };');
add('syntax-nested-export', JS, 'export of a name that only a function declares', 'function f() {\n\tvar a = 1;\n\treturn a;\n}\nexport { f, a };');
add('syntax-hoisted-export', JS, 'export of a var declared in a block, of a function and of an import', "import { x } from './other.js';\n{\n\tvar a = 1;\n}\nfunction f() {}\nexport { a, f, x };");
add('syntax-duplicate-export', JS, 'Two exports with the same name', 'const a = 1;\nexport { a, a };');
add('syntax-script-only', JS, 'A with statement is not allowed in a Module', 'with (Math) max(1);');
add('syntax-bom', JS, 'A leading U+FEFF is removed', '\uFEFFexport const a = 1;');
add('syntax-bom-twice', JS, 'After a leading U+FEFF, a second one is ECMAScript white space', '\uFEFF\uFEFFexport const a = 1;');
add('syntax-empty', JS, 'An empty module', '');
add('syntax-type-annotation', NO_TS, 'A type annotation', 'export const a: number = 1;');
add('syntax-type-declaration', NO_TS, 'A type declaration', 'type A = number;\nexport const a = 1;');
add('syntax-as', NO_TS, 'A type assertion', 'export const a = 1 as number;');
add('syntax-type-export', NO_TS, 'A type-only import', "import type { A } from './types.js';\nexport const a = 1;");

// ---- exports -----------------------------------------------------------------------------------
const DERIVED = 'derived-invalid-export';
add('derived-declaration', DERIVED, 'export const of a derived', 'export const d = $derived(1);');
add('derived-pattern', DERIVED, 'export let of a pattern whose initializer is $derived.by', 'export let { a, b: [c = 1, ...r] } = $derived.by(() => ({ a: 1, b: [2] }));');
add('derived-second-declarator', DERIVED, 'export var with a derived as its second variable', 'export var a = 1, d = $derived(a);');
add('derived-specifier', DERIVED, 'An export specifier with an alias, the second of two', 'const a = 1;\nlet d = $derived(a);\nexport { a, d as e };');
add('derived-default', DERIVED, 'export default of an identifier that is a derived', 'const d = $derived(1);\nexport default d;');
add('derived-default-value', [DERIVED, 'default-export'], 'export default of an expression that reads a derived, and of a function that returns it, is accepted', 'const d = $derived(1);\nexport const get = () => d;\nexport default { get d() { return d; } };');
add('derived-shadowed', DERIVED, 'A derived of a function with the name of an exported constant', 'const d = 1;\nexport function f() {\n\tconst d = $derived(1);\n\treturn () => d;\n}\nexport { d };');

const STATE = 'state-invalid-export';
const OK = 'state-export-ok';
add('state-declaration', STATE, 'export let of a state that a function reassigns', 'export let s = $state(1);\nexport const set = (v) => {\n\ts = v;\n};');
add('state-raw-specifier', STATE, 'An export specifier for a $state.raw that is updated', 'let s = $state.raw(1);\ns++;\nexport { s as t };');
add('state-default', STATE, 'export default of a state that is a destructuring target', 'let s = $state(1);\nexport const set = (v) => {\n\t({ a: [s] } = v);\n};\nexport default s;');
add('state-nested', STATE, 'A nested function reassigns the state before its declaration', 'export class A {\n\tm() {\n\t\treturn () => (s ||= 1);\n\t}\n}\nexport let s = $state(1);');
add('state-never', OK, 'The three forms with states that are only read', 'export const a = $state(1), { b } = $state({ b: 1 });\nlet c = $state.raw(1);\nconst e = $state({});\nexport { c, c as f };\nexport default e;');
add('state-mutated', OK, 'The properties of an exported state are assigned, updated and deleted', "export const s = $state({ a: 1, b: { c: 1 } });\ns.a = 2;\ns.b.c++;\ns['a'] += 1;\n[s.a] = [3];\ndelete s.a;");
add('state-shadowed', OK, 'An assignment to a parameter with the name of the exported state', 'export let s = $state(1);\nexport function f(s) {\n\ts = 2;\n\treturn s;\n}');
add('state-plain-reassigned', [OK, STATE], 'A reassigned variable that is no state is exported', 'export let s = 1;\ns = 2;');

const DEFAULT = 'default-export';
add('default-function', DEFAULT, 'export default of a function', 'export default function f() {}');
add('default-class', DEFAULT, 'export default of a class with state', 'export default class {\n\ta = $state(1);\n}');
add('default-state-call', DEFAULT, 'export default of an identifier that is no state', 'const a = $state.snapshot({});\nexport default a;');
add('default-specifier', DEFAULT, 'The exported name default in a specifier', 'const a = 1;\nexport { a as default };');

// ---- names that start with $ -------------------------------------------------------------------
const DOLLAR = 'dollar-dollar';
const GLOBAL = 'dollar-global';
const STORE = 'store-subscription';
add('dollar-alone', DOLLAR, 'A reference to $', 'export const a = () => $;');
add('dollar-alone-member', DOLLAR, 'A call of a method of $', "$.get('/');");
add('dollar-dollar-assigned', DOLLAR, 'An assignment to a name that starts with $$', '$$a = 1;');
add('dollar-dollar-prefix', DOLLAR, 'A name that only starts like $$props', 'export const a = () => $$propsx;');
add('dollar-dollar-exempt', [DOLLAR, GLOBAL], '$$props, $$restProps and $$slots are references to global variables', 'export const a = () => [$$props, $$restProps, $$slots];');
add('dollar-dollar-parameter', DOLLAR, 'A parameter with the name $ is no free reference', 'export const f = ($) => $(1);');
add('dollar-global', GLOBAL, 'References to and assignments of undeclared names', 'export const a = () => $foo;\n$bar = $foo.b;\n$bar++;\nexport const t = typeof $baz;');
add('dollar-global-of-rune', GLOBAL, 'A name that only starts like a rune', 'export const a = () => $states;');
add('store-declared', STORE, 'A reference $s in a function, and s declared after it', 'export const f = () => $s;\nconst s = 1;');
add('store-imported', STORE, 'A reference $s with an imported s', "import { s } from './stores.js';\nexport const a = $s;");
add('store-assigned', STORE, 'An assignment to $s', "import s from './stores.js';\n$s = 1;");
add('store-function', STORE, 'A reference $s with a function s', 'function s() {}\n$s;');
add('store-hoisted', STORE, 'A reference $s with a var s in a block of the top level', 'if (Math.random() > 1) {\n\tvar s = 1;\n}\nexport const a = () => $s;');
add('store-nested', [STORE, GLOBAL], 'A reference $s with s declared only in a function, a block and a parameter', 'export function f(s) {\n\treturn $s;\n}\n{\n\tlet t = 1;\n\tt = $t;\n}');
add('store-rune-names', [STORE, 'runes'], 'Rune names with variables of the same names', 'let state = 1;\nlet derived = 2, effect = 3;\nexport const s = $state(state);\nconst d = $derived(derived);\nexport const g = () => d;\nexport const r = $effect.root(() => effect);\nstate = 2;');

// ---- imports -----------------------------------------------------------------------------------
const IMPORT = 'internal-import';
add('import-internal', IMPORT, 'An import from svelte/internal/client', "import * as $$ from 'svelte/internal/client';".replace('$$', 'internal'));
add('import-internal-bare', IMPORT, 'An import of svelte/internal without bindings', "import 'svelte/internal';");
add('import-hooks', IMPORT, 'beforeUpdate, with an alias', "import { onMount, beforeUpdate as b } from 'svelte';\nexport { onMount, b };");
add('import-hooks-after', IMPORT, 'afterUpdate', "import { afterUpdate } from 'svelte';\nexport { afterUpdate };");
add('import-others', IMPORT, 'Other imports are accepted', "import { onMount } from 'svelte';\nimport { beforeUpdate } from './hooks.js';\nimport * as internal from './svelte/internal.js';\nexport { onMount, beforeUpdate, internal };");

// ---- runes, whatever the options are -----------------------------------------------------------
const RUNES = 'runes';
const VALID = 'export const s = $state({ a: 1 });\nconst d = $derived(s.a);\nexport const get = () => d;';
add('runes-false', RUNES, 'Runes with the option runes: false', VALID, { runes: false });
add('runes-false-placement', RUNES, 'A rune in a wrong place with the option runes: false', 'export const f = () => [$state(1)];', { runes: false });
add('runes-false-name', RUNES, 'An unknown property of a rune with the option runes: false', 'export const a = $state.foo(1);', { runes: false });
add('runes-false-store', [RUNES, STORE], 'A rune name with a store of the same name and the option runes: false', "import { state } from './stores.js';\nexport const a = $state;\nexport const b = state;", { runes: false });
add('runes-false-class', RUNES, 'A derived of a class with the option runes: false', 'export class A {\n\ta = $state(1);\n\tb = $derived(this.a, 2);\n}', { runes: false });
add('runes-component-options', RUNES, 'The options of a component, one with an invalid value, have no effect', VALID, { css: 'none', accessors: true, customElement: true, immutable: true, preserveComments: 1 });
add('runes-removed-options', RUNES, 'A removed option has no effect', VALID, { runes: false, hydratable: true, legacy: 1 });
add('runes-unknown-option', RUNES, 'An unknown option is an error, and is reported before a syntax error', '<p>text</p>', { runes: false, unknown: 1 }, true);

// ---- top-level await ---------------------------------------------------------------------------
const AWAIT = 'top-level-await';
add('await-everywhere', AWAIT, 'await in an initializer, a block, an exported value and an expression statement', "const a = await 1;\nawait a;\nif (await a) {\n\tawait 2;\n}\nexport const { b } = await import('./other.js'), s = $state(await 1);\nexport default await a;");
add('await-for', AWAIT, 'for await at the top level', 'let n = 0;\nfor await (const a of [1, 2]) n += a;\nexport { n };');
add('await-default-derived', [AWAIT, DEFAULT], 'export default of an await whose operand is a derived is no export of the derived', 'const d = $derived(1);\nexport default await d;');
add('await-derived', AWAIT, 'Only the await in the argument of a derived needs the option', 'const a = await 1;\nconst d = $derived(await a);\nexport const get = () => d;');
add('await-derived-function', AWAIT, 'An await in a function in the argument of a derived', 'const d = $derived(async () => await 1);\nexport const get = () => d;\nawait 1;');
add('await-derived-option', AWAIT, 'With the option, the await in the argument of a derived is accepted', 'const a = await 1;\nconst d = $derived(await a);\nexport const get = () => d;', { experimental: { async: true } });

// ---- labels ------------------------------------------------------------------------------------
const LABEL = 'labeled-dollar';
add('label-statements', LABEL, 'Statements labelled $ at the top level and inside others', 'let a = 1, b;\n$: b = a * 2;\n$: {\n\tb++;\n\tbreak $;\n}\n$: for (;;) {\n\ta: $$: break $;\n}\nexport const get = () => b;'.replace('$$:', '{\n\t\tbreak a;\n\t}'));
add('label-undeclared', [LABEL, GLOBAL], 'An assignment in a statement labelled $ declares nothing: $x is no store subscription', '$: x = 1;\nexport const a = () => $x;');
add('label-var', [LABEL, STORE], 'A var in a statement labelled $ is declared at the top level', '$: {\n\tvar x = 1;\n}\nexport { x };\nexport const a = () => $x;');
add('label-state', [LABEL, STATE], 'An assignment in a statement labelled $ reassigns an exported state', 'export let s = $state(1);\n$: s = 2;');
add('label-rune', [LABEL, RUNES], 'An effect in a statement labelled $', 'export function f() {\n\t$: $effect(() => {});\n}\n$: f;');

// ---- the parser oracle -------------------------------------------------------------------------
/** @param {any} P the parser without the early error for the export of an undeclared name */
const lenient = (P) => P.extend((/** @type {any} */ B) => class extends B { checkLocalExport() {} });
const Parsers = { js: lenient(JSParser), ts: lenient(TSParser) };

/** The label `$` as it is written: esConverter puts such a statement in a block. @param {any} t @returns {any} */
function plainLabels(t) {
	if (Array.isArray(t)) return t.map(plainLabels);
	if (!t || typeof t !== 'object') return t;
	const inner = t.block?.body?.length === 1 ? t.block.body[0].labeled : undefined;
	if (inner?.dollar && inner.sp.start === t.block.sp.start && inner.sp.stop === t.block.sp.stop) return plainLabels(t.block.body[0]);
	return Object.fromEntries(Object.entries(t).map(([k, v]) => [k, plainLabels(v)]));
}

/** The abstract syntax of a module (`ModuleSyntax`), or null. @param {'js' | 'ts'} lang @param {string} text */
async function moduleSyntax(lang, text) {
	let program;
	try {
		program = Parsers[lang].parse(text, { ecmaVersion: 'latest', sourceType: 'module', locations: lang === 'ts' });
	} catch {
		return null;
	}
	const { conv, sp, ident } = esConverter(cpMap(text));
	const statements = program.body.map((/** @type {any} */ st) => {
		if (st.type === 'ExportDefaultDeclaration') return { exportDefault: { value: plainLabels(conv(st.declaration)) } };
		if (st.type === 'ExportAllDeclaration' || (st.type === 'ExportNamedDeclaration' && st.source)) return { reexport: { type: st.type, span: sp(st) } };
		if (st.type === 'ExportNamedDeclaration') {
			if (st.declaration) return { exported: { declaration: plainLabels(conv(st.declaration)) } };
			return { exportList: { specifiers: st.specifiers.map((/** @type {any} */ s) => [ident(s.local), sp(s)]), span: sp(st) } };
		}
		return { plain: { e: plainLabels(conv(st)) } };
	});
	let side = {};
	try {
		side = await moduleSideTable(text);
	} catch {
		// TypeScript, or the export of an undeclared name: the model does not check the module
	}
	return { statements, span: sp(program), side };
}

/** @param {string} cmd @param {any} input */
function model(cmd, input) {
	const out = JSON.parse(execFileSync(BIN, [cmd], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(`${cmd}: ${out.error}`);
	return out;
}

/** @type {string[]} */
const failures = [];
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
const count = (/** @type {string} */ k) => (stats[k] = (stats[k] ?? 0) + 1);
/** @param {any} o */
const objectText = (o) => JSON.stringify(o).replace(/"(\w+)":/g, '$1: ').replace(/,/g, ', ').replace(/\{/g, '{ ').replace(/\}/g, ' }');
const header = (/** @type {string} */ from) => `// Generated by tools/lean-packages/01-source-text-04.js from the Lean models\n// (${from}). Do not edit: regenerate.\nimport { defineTest } from '#harness';\n\n`;
/** @param {string} from @param {string[]} parts */
const testText = (from, parts) => `${header(from)}export default defineTest({\n${parts.map((p) => `\t${p}`).join(',\n')}\n});\n`;
/** @param {string[]} spec @param {string} description */
const head = (spec, description) => [`spec: ${JSON.stringify(spec)}`, `description: ${JSON.stringify(`${description} (generated from the Lean model)`)}`];

// ---- the early phase ---------------------------------------------------------------------------
const texts = cases.map((c) => (c.code === '' ? '' : `${c.code}\n`));
const inputs = [];
for (const [k, c] of cases.entries()) {
	const text = texts[k].replace(/^\uFEFF/, '');
	inputs.push({
		source: [...texts[k]].map((x) => x.codePointAt(0)),
		js: await moduleSyntax('js', text),
		ts: await moduleSyntax('ts', text),
		// the options that the harness sets come first
		compileOptions: optValue({ filename: '/main.svelte.js', generate: 'client', dev: false, ...c.options }, '/main.svelte.js')
	});
}
const outs = model('module-source', inputs);
for (const [k, c] of cases.entries()) {
	const out = outs[k];
	const fail = (/** @type {string} */ m) => failures.push(`${c.name}: ${m}`);
	if (out.error) {
		fail(out.error);
		continue;
	}
	if (!out.runesIgnored) fail('the option runes changes the result');
	if (c.spec.includes(`source.module.${NO_TS}`) && !inputs[k].ts) fail('the text is no TypeScript module either');
	/** @type {string[]} */
	let errors, warnings = [];
	if (out.result.checked) {
		for (const h of ['refsApart', 'declsApart', 'labelsIgnored', 'plainKept', 'awaitsKept']) if (!out[h]) fail(`${h} is false`);
		// the exports of the model are those of tools/lean-check/es.js, which also names functions and classes
		const names = (/** @type {any[]} */ l) => l.map((e) => `${e.name}:${e.start}`);
		const other = names((await moduleInput(texts[k].replace(/^\uFEFF/, ''))).exports.map((/** @type {any} */ e) => ({ name: e.name, start: e.span.start })));
		for (const e of names(out.exports)) if (!other.includes(e)) fail(`the export ${e} is not found by moduleInput`);
		const of = (/** @type {string} */ s) => out.result.checked.filter((/** @type {any} */ d) => d.severity === s).map((/** @type {any} */ d) => d.code);
		errors = [...new Set(of('error'))];
		warnings = of('warning').sort();
		const bad = out.exports.filter((/** @type {any} */ e) => e.bad).length;
		if (bad !== of('error').filter((/** @type {string} */ e) => /^(state|derived)_invalid_export$/.test(e)).length) fail('the bad exports are not those reported');
	} else errors = [out.result.syntaxError ?? out.result.optionsError];
	// the specification does not order early errors
	if (errors.length > 1) fail(`several codes: ${errors}`);
	const [code] = errors;
	const reference = (() => {
		try {
			return compileModule(texts[k], { filename: '/main.svelte.js', generate: 'client', dev: false, ...c.options }).warnings.map((w) => w.code).sort();
		} catch (/** @type {any} */ e) {
			return e.code ?? String(e);
		}
	})();
	if (JSON.stringify(reference) !== JSON.stringify(code ?? warnings)) fail(`the reference gives ${JSON.stringify(reference)}, the model ${JSON.stringify(code ?? warnings)}`);
	if (c.only) continue;
	count(code ?? 'compile');
	files.set(`${c.name}/main.svelte.js`, texts[k]);
	files.set(`${c.name}/test.js`, testText('formal/lean/SvelteStatic, `module-source`', [
		...head(c.spec, c.description),
		`kind: '${code ? 'compile-error' : 'compile'}'`,
		...(c.options ? [`compileOptions: ${objectText(c.options)}`] : []),
		code ? `error: { code: '${code}' }` : `warnings: ${JSON.stringify(warnings)}`
	]));
}

// ---- the evaluation of statements labelled $ ----------------------------------------------------
/** @typedef {number | string | { v: number } | { add: [E, E] }} E a string is a name in the generated code */
/** @typedef {any} S a statement of `script-labels` */
/** @param {E} e @returns {string} */
const expText = (e) => (typeof e !== 'object' ? String(e) : 'v' in e ? `x${e.v}` : `${expText(e.add[0])} + ${expText(e.add[1])}`);
/** @param {S} s @returns {string} */
function stmText(s) {
	if ('log' in s) return `out.push(${expText(s.log)});`;
	if ('set' in s) return `x${s.set[0]} = ${expText(s.set[1])};`;
	if ('if' in s) return `if (${expText(s.if[0])}) ${stmText(s.if[1])} else ${stmText(s.if[2])}`;
	if ('block' in s) return `{ ${s.block.map(stmText).join(' ')} }`;
	if ('label' in s) return `${s.label[0]}: ${stmText(s.label[1])}`;
	return `break ${s.break};`;
}
const D = '$';
/** @type {Array<{ name: string, description: string, vals: number[], items: any[], script: any[], ops: any[] }>} */
const programs = [
	{
		name: 'run-label-assignment', description: 'Assignments and output labelled $ are evaluated once and in order; later changes evaluate nothing', vals: [1, 0],
		items: [{ body: { log: 100 } }, { label: D, body: { set: [1, { add: [{ v: 0 }, 1] }] } }, { label: D, body: { log: { v: 1 } } }, { body: { set: [0, 5] } }, { body: { log: { v: 1 } } }],
		script: [{ log: { v: 0 } }, { log: { v: 1 } }], ops: [{ set: [0, 7] }, { set: [1, 9] }]
	},
	{
		name: 'run-label-order', description: 'A statement labelled $ that reads a variable is evaluated before the later statement that assigns it', vals: [2, 3],
		items: [{ label: D, body: { block: [{ log: { v: 1 } }, { set: [0, { add: [{ v: 0 }, { v: 1 }] }] }] } }, { body: { set: [1, 4] } }, { label: D, body: { log: { add: [{ v: 0 }, { v: 1 }] } } }],
		script: [{ log: { v: 1 } }], ops: [{ set: [1, 0] }, { set: [0, 1] }]
	},
	{
		name: 'run-label-break', description: 'break $ leaves the statement labelled $, also from inside another label', vals: [0, 1],
		items: [
			{ label: D, body: { block: [{ log: 1 }, { if: [{ v: 1 }, { break: D }, { block: [] }] }, { log: 2 }] } },
			{ label: D, body: { label: ['a', { block: [{ if: [{ v: 0 }, { break: D }, { break: 'a' }] }, { log: 3 }] }] } },
			{ body: { log: 4 } }
		],
		script: [{ log: 5 }], ops: [{ set: [0, 1] }, { set: [1, 0] }]
	}
];
for (const p of programs) {
	const flushes = p.ops.flatMap((o) => [o, { flush: true }]);
	const out = model('module-labels', { vals: p.vals, items: p.items, script: { runes: true, items: p.script.map((body) => ({ body })) }, ops: flushes });
	if (JSON.stringify(out.module) !== JSON.stringify(out.ecma) || out.ops.some((/** @type {any[]} */ l) => l.length)) failures.push(`${p.name}: ${JSON.stringify(out)}`);
	const state = p.vals.map((v, i) => `let x${i} = $state(${v});`);
	const items = p.items.map(({ label, body }) => (label ? `${label}: ` : '') + stmText(body));
	const api = p.vals.map((_, i) => `export const get${i} = () => x${i};\nexport const set${i} = (v) => {\n\tx${i} = v;\n};`);
	files.set(`${p.name}/labels.svelte.js`, `export const out = [];\n${state.join('\n')}\n${items.join('\n')}\n${api.join('\n')}\n`);
	const used = p.vals.map((_, i) => i);
	const script = p.script.map((s) => `\t${stmText(s).replace(/\bx(\d+)\b/g, 'get$1()')}`);
	files.set(`${p.name}/main.svelte`, `<script>\n\timport { out, ${used.flatMap((i) => [`get${i}`, `set${i}`]).join(', ')} } from './labels.svelte.js';\n\n${script.join('\n')}\n\texport const written = () => out;\n\texport const sets = [${used.map((i) => `set${i}`).join(', ')}];\n</script>\n\n<p>{out.join(' ')}</p>\n<p>{${used.map((i) => `get${i}()`).join('} {')}}</p>\n`);
	const all = [...out.module, ...out.mount];
	const values = (() => {
		// the values at the mount: the model with no operation
		return model('module-labels', { vals: p.vals, items: p.items, script: { runes: true, items: p.script.map((body) => ({ body })) }, ops: [] }).vals;
	})();
	files.set(`${p.name}/test.js`, testText('formal/lean/SvelteReactivity, `module-labels`', [
		...head([`source.module.${LABEL}`], p.description),
		`kind: 'runtime'`,
		`modes: ['client', 'server']`,
		`html: ${JSON.stringify(`<p>${all.join(' ')}</p> <p>${values.join(' ')}</p>`)}`,
		`test({ assert, target, instance, flushSync }) {\n${p.ops.map((o) => `\t\tinstance.sets[${o.set[0]}](${o.set[1]});\n\t\tflushSync();\n`).join('')}\t\tassert.deepEqual(instance.written(), ${objectText(all)});\n\t\tassert.htmlEqual(target.innerHTML, ${JSON.stringify(`<p>${all.join(' ')}</p> <p>${out.vals.join(' ')}</p>`)});\n\t}`
	]));
	count('runtime');
}

// ---- top-level await ---------------------------------------------------------------------------
/** @typedef {any} T a statement of `module-await` */
/** @param {T[]} l @param {string} t @returns {string} */
const awaitBlock = (l, t) => `{\n${l.map((s) => awaitText(s, `${t}\t`)).join('')}${t}}`;
/** @param {T} s @param {string} t the indentation @returns {string} */
function awaitText(s, t) {
	if ('log' in s) return `${t}out.push(${expText(s.log)});\n`;
	if ('set' in s) return `${t}x${s.set[0]} = ${expText(s.set[1])};\n`;
	if ('throw' in s) return `${t}throw ${expText(s.throw)};\n`;
	if ('await' in s) return `${t}x${s.await[0]} = await (${expText(s.await[1])});\n`;
	if ('awaitPromise' in s) return `${t}x${s.awaitPromise[0]} = await p${s.awaitPromise[1]};\n`;
	if ('if' in s) return `${t}if (${expText(s.if[0])}) ${awaitBlock(s.if[1], t)} else ${awaitBlock(s.if[2], t)}\n`;
	if ('forAwait' in s) {
		const [x, es, body] = s.forAwait;
		return `${t}for await (const v of [${es.map(expText).join(', ')}]) ${awaitBlock([{ set: [x, 'v'] }, ...body], t)}\n`;
	}
	const [a, x, b] = s.try;
	return `${t}try ${awaitBlock(a, t)} catch (e) ${awaitBlock([{ set: [x, 'e'] }, ...b], t)}\n`;
}
const x = (/** @type {number} */ v) => ({ v });
/** @type {Array<{ name: string, description: string, vars: number, promises?: any[], stmts: T[], importer: E }>} */
const awaits = [
	{
		name: 'run-await', description: 'The statements after a top-level await are evaluated in order with its value, and the importing module after all of them', vars: 3,
		stmts: [{ log: 1 }, { await: [0, 2] }, { log: x(0) }, { await: [1, { add: [x(0), 5] }] }, { await: [2, 4] }, { log: { add: [x(1), x(2)] } }],
		importer: { add: [x(1), 100] }
	},
	{
		name: 'run-await-promise', description: 'await of a promise that is fulfilled, of one that is rejected in a try statement, and in the catch block', vars: 2, promises: [{ ok: 3 }, { error: 7 }],
		stmts: [{ awaitPromise: [0, 0] }, { log: x(0) }, { try: [[{ log: 4 }, { awaitPromise: [0, 1] }, { log: 5 }], 1, [{ log: x(1) }, { await: [1, { add: [x(1), 1] }] }, { log: x(1) }]] }, { log: x(0) }],
		importer: x(1)
	},
	{
		name: 'run-await-rejected', description: 'A rejection at a top-level await ends the evaluation of the module, and the importing module is not evaluated', vars: 1, promises: [{ error: 7 }],
		stmts: [{ log: 1 }, { await: [0, 2] }, { log: x(0) }, { awaitPromise: [0, 0] }, { log: 3 }],
		importer: 100
	},
	{
		name: 'run-await-blocks', description: 'await in the branches of an if statement at the top level', vars: 2,
		stmts: [{ if: [x(0), [{ log: 1 }], [{ await: [0, 1] }, { log: 2 }]] }, { if: [x(0), [{ log: 3 }, { await: [1, 8] }, { if: [x(1), [{ await: [1, 9] }], []] }], [{ log: 4 }]] }, { log: x(1) }],
		importer: x(1)
	},
	{
		name: 'run-await-for', description: 'for await at the top level evaluates its body for each value, in order, with an await in the body, and also for no value', vars: 2,
		stmts: [{ log: 1 }, { forAwait: [0, [2, 3, 4], [{ log: x(0) }, { await: [1, { add: [x(1), x(0)] }] }]] }, { log: x(1) }, { forAwait: [0, [], [{ log: 5 }]] }, { log: x(0) }],
		importer: { add: [x(0), x(1)] }
	},
	{
		name: 'run-await-for-throw', description: 'An exception in the body of for await ends the loop', vars: 2,
		stmts: [{ try: [[{ forAwait: [0, [1, 2, 3], [{ log: x(0) }, { if: [x(1), [{ throw: 9 }], [{ set: [1, 1] }]] }]] }, { log: 5 }], 1, [{ log: x(1) }]] }, { log: x(0) }],
		importer: x(1)
	}
];
for (const p of awaits) {
	const out = model('module-await', { promises: p.promises ?? [], stmts: p.stmts, importer: p.importer });
	const { log, turns, exc, importer } = out.ecma;
	const last = out.steps[turns];
	const all = exc === null ? [...log, importer] : log;
	if (out.steps.length !== turns + 1 || JSON.stringify(last) !== JSON.stringify(all) || JSON.stringify(out.uncaught) !== JSON.stringify(exc === null ? [] : [exc])) failures.push(`${p.name}: ${JSON.stringify(out)}`);
	// the length of the output before each turn of the module: `watch` is queued before the module awaits
	const seen = out.steps.slice(0, turns).map((/** @type {any[]} */ l) => l.length);
	const promises = (p.promises ?? []).map((r, i) => ('ok' in r ? `const p${i} = Promise.resolve(${r.ok});\n` : `const p${i} = Promise.reject(${r.error});\np${i}.catch(() => {});\n`));
	const vars = Array.from({ length: p.vars }, (_, i) => `let x${i} = $state(0);\n`);
	files.set(`${p.name}/log.js`, `export const out = [];\nexport const seen = [];\n\n/** Notes the length of the output in each of the next n turns of the microtask queue. */\nexport function watch(n) {\n\tif (n === 0) return;\n\tqueueMicrotask(() => {\n\t\tseen.push(out.length);\n\t\twatch(n - 1);\n\t});\n}\n`);
	files.set(`${p.name}/steps.svelte.js`, `import { out, watch } from './log.js';\n\n${promises.join('')}${vars.join('')}watch(${turns});\n${p.stmts.map((s) => awaitText(s, '')).join('')}export default () => (${expText(p.importer)});\n`);
	files.set(`${p.name}/importer.svelte.js`, `import { out } from './log.js';\nimport value from './steps.svelte.js';\n\nout.push(value());\n`);
	files.set(`${p.name}/main.svelte.js`, `import { out, seen } from './log.js';\n\nlet error = null;\ntry {\n\tawait import('./importer.svelte.js');\n} catch (e) {\n\terror = e;\n}\nexport { out, seen, error };\n`);
	const body = `\t\tassert.deepEqual(module.out, ${objectText(all)});\n\t\tassert.deepEqual(module.seen, ${objectText(seen)});\n\t\tassert.equal(module.error, ${exc});\n\t}`;
	files.set(`${p.name}/test.js`, testText('formal/lean/SvelteReactivity, `module-await`', [
		...head([`source.module.${AWAIT}`, `source.module.${DEFAULT}`], p.description),
		`kind: 'runtime'`,
		`test({ assert, module }) {\n${body}`,
		`testServer({ assert, module }) {\n${body}`
	]));
	count('runtime');
}

// ---- global variables --------------------------------------------------------------------------
{
	const code = 'export const read = () => $svelteSpecPkg;\nexport const write = (v) => {\n\t$svelteSpecPkg = v;\n};\nexport function nested(svelteSpecPkg) {\n\treturn [$svelteSpecPkg, svelteSpecPkg];\n}\n';
	const [out] = model('module-source', [{ source: [...code].map((x) => x.codePointAt(0)), js: await moduleSyntax('js', code), ts: null, compileOptions: optValue({}, '') }]);
	if (!out.result.checked || out.result.checked.length || !out.refsApart) failures.push(`run-dollar-global: ${JSON.stringify(out)}`);
	const body = `\t\tglobalThis.$svelteSpecPkg = 1;\n\t\ttry {\n\t\t\tassert.equal(module.read(), 1);\n\t\t\tmodule.write(2);\n\t\t\tassert.equal(globalThis.$svelteSpecPkg, 2);\n\t\t\tassert.deepEqual(module.nested(3), [2, 3]);\n\t\t} finally {\n\t\t\tdelete globalThis.$svelteSpecPkg;\n\t\t}\n\t}`;
	files.set('run-dollar-global/main.svelte.js', code);
	files.set('run-dollar-global/test.js', testText('formal/lean/SvelteStatic, `module-source`: the names resolve to no declaration and are no runes', [
		...head([`source.module.${GLOBAL}`, `source.module.${STORE}`], 'An undeclared name that starts with $ is a global variable, also with a parameter of the name without $'),
		`kind: 'runtime'`,
		`test({ assert, module }) {\n${body}`,
		`testServer({ assert, module }) {\n${body}`
	]));
	count('runtime');
}

const total = [...files.keys()].filter((f) => f.endsWith('/test.js')).length;
if (new Set(cases.map((c) => c.name)).size !== cases.length) failures.push('two cases have the same name');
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
	console.log(`${NAME}: ${total} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: total, ...stats }, null, 1));
}
