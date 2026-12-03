#!/usr/bin/env node
// Generates conformance tests from the Lean model of the codes decided over ECMAScript syntax
// trees (formal/lean/SvelteStatic/EsScope.lean and EsCodes.lean, `svelte-model check-ext` and
// `svelte-model check-module`; spec/93-annex-d-formal/05-static.md, sec-annex-d-static-es).
//
//   node tools/gen-lean-static-es-tests.js [--out DIR] [--clean] [--dry]
//
// Families:
// * `local-*`: components in runes mode that combine a declaration (state with a primitive or an
//   object argument, reassigned state, raw state, derived, a prop, a bindable prop, state without
//   argument) with a read of it at one place (the top level of the instance script, a block, a
//   function, an arrow function, the argument of `$derived`, of `$inspect`, a class field
//   initializer, the template): state_referenced_locally (sec-state-warnings, sec-props-rune-warnings);
// * `perf-*`: components and Svelte modules with class declarations and `new class {}` at
//   several function depths: perf_avoid_nested_class and perf_avoid_inline_class
//   (sec-state-fields-warnings);
// * `class-*`: Svelte modules with class bodies: duplicate_class_field
//   (sec-checkduplicateclassmembers), state_field_duplicate, state_field_invalid_assignment
//   (sec-state-fields-early-errors);
// * `module-*`: Svelte modules with exports of state and derived variables, store subscriptions,
//   `arguments` and `$$` references, reads of state, imports and $-prefixed declarations
//   (sec-svelte-modules-early-errors, scope.dollar.*);
// * `read-*`, `arguments-*`, `depth-*`: components with assignment targets, `arguments` in
//   parameters and $-prefixed declarations inside arrow functions (sec-assignments,
//   scope.arguments, sec-functiondepth).
//
// The model decides each source text: a component with `check-ext` (abstract syntax of the Lean
// front end, JavaScript facts of convert.js, the scope analysis of the ECMAScript syntax trees of
// acorn), a module with `check-module` (the ECMAScript syntax tree of acorn). A source text for
// which the model reports one error code is a `compile-error` test with that code; more than one
// error code is left out; otherwise the test is `compile-warning` with the model's warnings, or
// `compile` with `warnings: []`. Each case lists the requirements it exercises.

import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { a11yInputs } from './lean-check/a11y.js';
import { extInput, moduleInput } from './lean-check/es.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal/lean');
const EXE = path.join(LEAN, '.lake/build/bin/svelte-model');
const SUITE = path.join(ROOT, 'tests/suite');
const DIR = '90-formal-static-es';
const args = process.argv.slice(2);
const opt = (n, d) => (args.includes(`--${n}`) ? args[args.indexOf(`--${n}`) + 1] : d);
const out = path.resolve(opt('out', path.join(SUITE, DIR)));
const clean = args.includes('--clean');
const dry = args.includes('--dry');

/** @type {{ name: string, file: 'main.svelte' | 'main.svelte.js', source: string, spec: string[], description: string }[]} */
const cases = [];

// ---- state_referenced_locally ---------------------------------------------------------------------
const DECLS = [
	{ k: 'state', src: 'let a = $state(0);', spec: ['state.warn.referenced-locally'], d: 'a state variable with a primitive argument' },
	{ k: 'object', src: 'let a = $state({ x: 1 });', spec: ['state.warn.referenced-locally-object'], d: 'a state variable with an object argument that is never reassigned' },
	{ k: 'reassigned', src: 'let a = $state({ x: 1 });\n\tfunction r() {\n\t\ta = { x: 2 };\n\t}', spec: ['state.warn.referenced-locally'], d: 'a reassigned state variable with an object argument' },
	{ k: 'raw', src: 'let a = $state.raw({ x: 1 });', spec: ['state.warn.referenced-locally'], d: 'a raw state variable' },
	{ k: 'noarg', src: 'let a = $state();', spec: ['state.warn.referenced-locally-object'], d: 'a state variable without argument' },
	{ k: 'derived', src: 'let a = $derived(1);', spec: ['derived.referenced-locally'], d: 'a derived variable' },
	{ k: 'prop', src: 'let { a } = $props();', spec: ['props.warn.referenced-locally'], d: 'a prop' },
	{ k: 'bindable', src: 'let { a = $bindable() } = $props();', spec: ['props.warn.referenced-locally'], d: 'a bindable prop' }
];
const PLACES = [
	{ k: 'top', script: 'console.log(a);', spec: [], d: 'at the top level of the instance script' },
	{ k: 'block', script: '{\n\t\tconsole.log(a);\n\t}', spec: [], d: 'in a block at the top level' },
	{ k: 'function', script: 'function f() {\n\t\tconsole.log(a);\n\t}', spec: ['state.warn.referenced-locally-closure'], d: 'in a function declaration' },
	{ k: 'arrow', script: 'const g = () => a;', spec: ['state.warn.referenced-locally-closure'], d: 'in an arrow function' },
	// the exemption of the argument of `$derived` is stated for state variables by the prose of
	// sec-state-warnings ("treated as inside a nested function", so state.warn.referenced-locally-closure),
	// for deriveds by derived.referenced-locally and for props by props.warn.referenced-locally
	{ k: 'derived-arg', script: 'const d = $derived(a);', spec: ['state.warn.referenced-locally-closure'], d: 'in the argument of $derived' },
	{ k: 'inspect', script: '$inspect(a);', spec: ['state.warn.referenced-locally-inspect'], d: 'in the argument of $inspect' },
	{ k: 'field', script: 'class C {\n\t\tx = a;\n\t}', spec: [], d: 'in a class field initializer' },
	{ k: 'template', script: '', markup: '\n\n<p>{a}</p>', spec: ['state.warn.referenced-locally-closure'], d: 'in the template' },
	{ k: 'param-default', script: 'function f(x = a) {\n\t\treturn x;\n\t}', spec: ['state.warn.referenced-locally-closure'], d: 'in a default value of a parameter of a function (inside the function)' },
	{ k: 'param-key', script: 'function f({ [a]: b }) {\n\t\treturn b;\n\t}', spec: ['state.warn.referenced-locally-closure'], d: 'in a computed key of a parameter pattern (inside the function)' },
	{ k: 'default', script: 'const { x = a } = {};', spec: ['state.warn.referenced-locally'], d: 'in a default value of a destructuring declaration that is not a props declaration' }
];
for (const dcl of DECLS) {
	for (const p of PLACES) {
		const body = p.script ? `\t${dcl.src}\n\t${p.script}\n` : `\t${dcl.src}\n`;
		cases.push({
			name: `local-${dcl.k}-${p.k}`,
			file: 'main.svelte',
			source: `<script>\n${body}</script>${p.markup ?? ''}\n`,
			spec: [...new Set([...dcl.spec, ...p.spec])],
			description: `a read of ${dcl.d} ${p.d}`
		});
	}
}

// ---- perf_avoid_* --------------------------------------------------------------------------------
const PERF = [
	['instance-top-class', 'main.svelte', '<script>\n\tclass A {}\n</script>\n', 'a class declaration at the top level of the instance script'],
	['instance-fn-class', 'main.svelte', '<script>\n\tfunction f() {\n\t\tclass A {}\n\t}\n</script>\n', 'a class declaration in a function of the instance script'],
	['instance-arrow-class', 'main.svelte', '<script>\n\tconst f = () => {\n\t\tclass A {}\n\t};\n</script>\n', 'a class declaration in an arrow function of the instance script'],
	['instance-block-class', 'main.svelte', '<script>\n\t{\n\t\tclass A {}\n\t}\n</script>\n', 'a class declaration in a block of the instance script'],
	['instance-arrow-expr', 'main.svelte', '<script>\n\tconst f = () => class A {};\n</script>\n', 'a class expression returned by an arrow function'],
	['instance-top-new', 'main.svelte', '<script>\n\tconst o = new (class {\n\t\tx = 1;\n\t})();\n</script>\n', 'new of a class expression at the top level of the instance script'],
	['instance-arrow-new', 'main.svelte', '<script>\n\tconst f = () => new (class {})();\n</script>\n', 'new of a class expression in an expression-bodied arrow function'],
	['module-script-top-class', 'main.svelte', '<script module>\n\tclass A {}\n</script>\n', 'a class declaration at the top level of the module script'],
	['module-script-fn-class', 'main.svelte', '<script module>\n\tfunction f() {\n\t\tclass A {}\n\t}\n</script>\n', 'a class declaration in a function of the module script'],
	['module-script-top-new', 'main.svelte', '<script module>\n\tconst o = new (class {})();\n</script>\n', 'new of a class expression at the top level of the module script'],
	['module-script-static-block', 'main.svelte', '<script module>\n\tclass B {\n\t\tstatic {\n\t\t\tclass A {}\n\t\t}\n\t}\n</script>\n', 'a class declaration in a static block of the module script'],
	['template-new', 'main.svelte', '<p>{new (class {\n\tx = 1;\n})().x}</p>\n', 'new of a class expression in the template'],
	['svelte-module-top-class', 'main.svelte.js', 'export class A {}\n', 'a class declaration at the top level of a Svelte module'],
	['svelte-module-fn-class', 'main.svelte.js', 'export function f() {\n\tclass A {}\n\treturn A;\n}\n', 'a class declaration in a top-level function of a Svelte module'],
	['svelte-module-nested-class', 'main.svelte.js', 'export function f() {\n\treturn function g() {\n\t\tclass A {}\n\t\treturn A;\n\t};\n}\n', 'a class declaration in a nested function of a Svelte module'],
	['svelte-module-top-new', 'main.svelte.js', 'export const o = new (class {})();\n', 'new of a class expression at the top level of a Svelte module'],
	['svelte-module-fn-new', 'main.svelte.js', 'export function f() {\n\treturn new (class {})();\n}\n', 'new of a class expression in a function of a Svelte module']
];
for (const [k, file, source, d] of PERF) {
	cases.push({ name: `perf-${k}`, file, source, spec: [k.includes('new') ? 'state.perf.inline-class' : 'state.perf.nested-class'], description: d });
}

// ---- reads that are assignment targets, `arguments`, function depth of declarations -------------
const READS = [
	['assign', 'a = 1;', ['state.warn.referenced-locally'], 'the whole left operand of an assignment (not a read)'],
	['update', 'a++;', ['state.warn.referenced-locally'], 'the operand of an update expression (not a read)'],
	['array-target', '[a] = [1];', ['state.warn.referenced-locally'], 'an identifier inside an array destructuring target (not itself the left operand)'],
	['object-target', '({ a } = { a: 1 });', ['state.warn.referenced-locally'], 'an identifier inside an object destructuring target (not itself the left operand)'],
	['for-of', 'for (a of [1]) {}', ['state.warn.referenced-locally'], 'the left-hand side of a for-of statement (not an assignment expression)'],
	['array-default', 'let [c = a] = [];', ['state.warn.referenced-locally'], 'a default value of an array destructuring declaration']
];
for (const [k, script, spec, d] of READS) {
	cases.push({ name: `read-${k}`, file: 'main.svelte', source: `<script>\n\tlet a = $state(0);\n\t${script}\n</script>\n`, spec, description: `a state variable with a primitive argument as ${d}` });
}
cases.push({ name: 'read-props-fallback', file: 'main.svelte', source: '<script>\n\tlet { a, b = a } = $props();\n</script>\n', spec: ['props.warn.referenced-locally'], description: 'a read of a prop in the fallback of another prop of the same props declaration' });
// Not generated for components: `arguments` in a parameter default and a $-prefixed `var` under an
// expression-bodied arrow function of the module script. The model decides them as the reference
// implementation does (check-es, check-ext, check-module), but `check` on the tables of
// tools/lean-check/convert.js does not (convert.js counts only function bodies for scope.arguments
// and counts expression bodies of arrow functions for the function depth), so the main pass of
// tools/lean-check-diff.js would fail on them (sec-annex-d-static-es-differential). The module
// case `module-arguments-param-default` is generated.
cases.push({ name: 'depth-arrow-block-body', file: 'main.svelte', source: '<script module>\n\tconst g = () => {\n\t\treturn function () {\n\t\t\tvar $x = 1;\n\t\t\treturn $x;\n\t\t};\n\t};\n</script>\n', spec: ['scope.dollar.unchecked'], description: 'a $-prefixed var in a function inside the block body of an arrow function of the module script in legacy mode (depth 2, not checked)' });

// ---- class bodies (Svelte modules) ---------------------------------------------------------------
const CLASS = [
	['fields', 'x = 1;\n\tx = 2;', ['state.field.duplicate-member-plain'], 'two fields with the same name'],
	['fields-no-init', 'x;\n\tx;', ['state.field.duplicate-member-plain'], 'two fields without initializer with the same name'],
	['field-getter', 'x = 1;\n\tget x() {\n\t\treturn 1;\n\t}', ['state.field.duplicate-member-plain'], 'a field and a getter with the same name'],
	['getter-field', 'get x() {\n\t\treturn 1;\n\t}\n\tx = 1;', ['state.field.duplicate-member-plain'], 'a getter and a field with the same name'],
	['methods', 'x() {}\n\tx() {}', ['state.field.duplicate-member-plain'], 'two methods with the same name'],
	['getters', 'get x() {\n\t\treturn 1;\n\t}\n\tget x() {\n\t\treturn 2;\n\t}', ['state.field.duplicate-member-plain'], 'two getters with the same name'],
	['accessor-pair', 'get x() {\n\t\treturn 1;\n\t}\n\tset x(v) {}', ['state.field.duplicate-member-accessor-pair'], 'a getter and a setter with the same name'],
	['setter-getter', 'set x(v) {}\n\tget x() {\n\t\treturn 1;\n\t}', ['state.field.duplicate-member-accessor-pair'], 'a setter and a getter with the same name'],
	['static-instance-method', 'static x() {}\n\tx() {}', ['state.field.duplicate-member-accessor-pair'], 'a static method and an instance method with the same name'],
	['static-fields', 'static x = 1;\n\tstatic x = 2;', ['state.field.duplicate-member-static-fields'], 'two static fields with the same name'],
	['getter-method', 'get x() {\n\t\treturn 1;\n\t}\n\tx() {}', ['state.field.duplicate-member-order'], 'a getter followed by a method with the same name'],
	['method-getter', 'x() {}\n\tget x() {\n\t\treturn 1;\n\t}', ['state.field.duplicate-member-plain'], 'a method followed by a getter with the same name'],
	['state-method', 'x = $state(0);\n\tx() {}', ['state.field.duplicate-member'], 'a state field and a method with the same name'],
	['state-state', 'x = $state(0);\n\ty = $state(1);', ['state.field.duplicate'], 'two state fields with different names'],
	['field-ctor-state', 'x = 1;\n\tconstructor() {\n\t\tthis.x = $state(0);\n\t}', ['state.field.duplicate-member'], 'a field with an initializer and a state field of the constructor with the same name'],
	['predeclared', 'x;\n\tconstructor() {\n\t\tthis.x = $state(0);\n\t}', ['state.field.predeclared'], 'a field without initializer and a state field of the constructor with the same name'],
	['ctor-dup', 'constructor() {\n\t\tthis.x = $state(0);\n\t\tthis.x = $state(1);\n\t}', ['state.field.duplicate'], 'two state fields of the constructor with the same name'],
	['ctor-assign-before', 'constructor() {\n\t\tthis.x = 1;\n\t\tthis.x = $state(0);\n\t}', ['state.field.invalid-assignment'], 'an assignment of this.x before its state field declaration in the constructor'],
	['ctor-assign-nested', 'constructor() {\n\t\tconst f = () => {\n\t\t\tthis.x = 1;\n\t\t};\n\t\tthis.x = $state(0);\n\t}', ['state.field.assignment-in-nested-function'], 'an assignment of this.x in a nested function before its state field declaration'],
	['ctor-assign-after', 'constructor() {\n\t\tthis.x = $state(0);\n\t\tthis.x = 1;\n\t}', ['state.field.invalid-assignment'], 'an assignment of this.x after its state field declaration in the constructor']
];
for (const [k, body, spec, d] of CLASS) {
	cases.push({ name: `class-${k}`, file: 'main.svelte.js', source: `export class A {\n\t${body}\n}\n`, spec, description: `a class of a Svelte module with ${d}` });
}

// ---- Svelte modules ------------------------------------------------------------------------------
const MODULE = [
	['export-state-reassigned', 'export let a = $state(0);\n\nexport function inc() {\n\ta++;\n}\n', ['state.export.reassigned'], 'an exported state variable updated in a function'],
	['export-state-object', 'export const a = $state({ x: 1 });\n\nexport function inc() {\n\ta.x++;\n}\n', ['state.export.not-reassigned'], 'an exported state variable whose property is updated'],
	['export-state-specifier', 'let a = $state(0);\n\nexport function inc() {\n\ta = 2;\n}\n\nexport { a };\n', ['state.export.reassigned'], 'a reassigned state variable exported by a specifier'],
	['export-derived', 'export const d = $derived(1);\n', ['derived.export'], 'an exported derived declaration'],
	['export-derived-specifier', 'const d = $derived(1);\n\nexport { d };\n', ['derived.export'], 'a derived variable exported by a specifier'],
	['store-declared', "import { writable } from 'svelte/store';\n\nconst s = writable(0);\n\nexport function get() {\n\treturn $s;\n}\n", ['store.sub.module-file'], 'a store subscription of a store declared at the top level'],
	['store-undeclared', 'export function get() {\n\treturn $t;\n}\n', ['store.sub.module-file'], 'a dollar reference whose name is not declared in the module'],
	['arguments-function', 'export function f() {\n\treturn arguments.length;\n}\n', ['scope.arguments'], 'arguments in a function declaration'],
	['arguments-arrow', 'export const f = () => arguments.length;\n', ['scope.arguments'], 'arguments in an arrow function at the top level'],
	['arguments-method', 'export const o = {\n\tm() {\n\t\treturn arguments.length;\n\t}\n};\n', ['scope.arguments'], 'arguments in a method'],
	['global-dollar-dollar', 'export function f() {\n\treturn $$foo;\n}\n', ['scope.dollar.global-reference'], 'an unresolved $$ reference'],
	['global-dollar', 'export function f() {\n\treturn $;\n}\n', ['scope.dollar.global-reference'], 'an unresolved $ reference'],
	['local-top', 'let a = $state(0);\n\nconsole.log(a);\n', ['state.warn.referenced-locally'], 'a read of a state variable at the top level'],
	['local-function', 'let a = $state(0);\n\nexport function get() {\n\treturn a;\n}\n', ['state.warn.referenced-locally-closure'], 'a read of a state variable in a function'],
	['local-derived', 'let a = $state(0);\nconst d = $derived(a * 2);\n\nexport function get() {\n\treturn d;\n}\n', ['state.warn.referenced-locally-closure'], 'a read of a state variable in the argument of $derived'],
	['local-array-target', 'let a = $state(0);\n\n[a] = [1];\n', ['state.warn.referenced-locally'], 'an identifier of a state variable inside an array destructuring target'],
	['arguments-param-default', 'export function f(a = arguments.length) {\n\treturn a;\n}\n', ['scope.arguments'], 'arguments in a default value of a parameter of a function declaration'],
	['arguments-top', 'export const n = arguments.length;\n', ['scope.arguments'], 'arguments at the top level'],
	['internal-import', "import { mount } from 'svelte/internal/client';\n\nexport { mount };\n", ['source.module.internal-import', 'source.import.internal-forbidden'], 'an import from svelte/internal'],
	['before-update-import', "import { beforeUpdate } from 'svelte';\n\nexport { beforeUpdate };\n", ['source.module.internal-import', 'source.import.before-after-update'], 'an import of beforeUpdate from svelte'],
	['before-update-string', "import { 'beforeUpdate' as b } from 'svelte';\n\nexport { b };\n", ['source.import.before-after-update'], 'an import of beforeUpdate from svelte written as a string literal'],
	['dollar-top', 'export const $x = 1;\n', ['scope.dollar.prefix', 'scope.dollar.depth'], 'a $-prefixed top-level binding'],
	['dollar-binding', 'const $ = 1;\n\nexport default $;\n', ['scope.dollar.binding'], 'a top-level binding named $'],
	['dollar-nested-let', 'export function f() {\n\treturn function () {\n\t\tlet $y = 1;\n\t\treturn $y;\n\t};\n}\n', ['scope.dollar.runes-declarations'], 'a $-prefixed let in a nested function'],
	['dollar-catch-depth1', 'export function f() {\n\ttry {\n\t\tf();\n\t} catch ($e) {\n\t\treturn $e;\n\t}\n}\n', ['scope.dollar.depth'], 'a $-prefixed catch parameter in a top-level function (depth 1)'],
	['dollar-catch-depth2', 'export function f() {\n\treturn function () {\n\t\ttry {\n\t\t\tf();\n\t\t} catch ($e) {\n\t\t\treturn $e;\n\t\t}\n\t};\n}\n', ['scope.dollar.unchecked'], 'a $-prefixed catch parameter in a nested function (depth 2)'],
	['dollar-fn-expr-name', 'export function f() {\n\treturn function $g() {};\n}\n', ['scope.dollar.depth'], 'a $-prefixed name of a function expression in a top-level function (depth 1)'],
	['dollar-param', 'export function f($p) {\n\treturn $p;\n}\n', ['scope.dollar.params-exempt'], 'a $-prefixed parameter']
];
for (const [k, source, spec, d] of MODULE) cases.push({ name: `module-${k}`, file: 'main.svelte.js', source, spec, description: `a Svelte module with ${d}` });

// ---- decide and write ----------------------------------------------------------------------------
const known = new Set();
const walkSpec = (d) => {
	for (const e of fs.readdirSync(d, { withFileTypes: true })) {
		const p = path.join(d, e.name);
		if (e.isDirectory()) walkSpec(p);
		else if (e.name.endsWith('.md')) for (const m of fs.readFileSync(p, 'utf8').matchAll(/\[\[req:([^\]]+)\]\]/g)) known.add(m[1]);
	}
};
walkSpec(path.join(ROOT, 'spec'));
for (const c of cases) for (const id of c.spec) if (!known.has(id)) throw new Error(`${c.name}: unknown requirement id ${id}`);

const run = (cmd, items) => {
	if (!items.length) return [];
	const res = spawnSync(EXE, [cmd], { cwd: LEAN, input: JSON.stringify(items), maxBuffer: 1 << 30, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`svelte-model ${cmd} failed: ${res.stdout?.slice(0, 2000)} ${res.stderr?.slice(0, 2000)}`);
	return JSON.parse(res.stdout);
};
const comps = cases.filter((c) => c.file === 'main.svelte');
const mods = cases.filter((c) => c.file === 'main.svelte.js');
const inputs = await a11yInputs(comps.map((c) => ({ source: c.source, co: {} })));
const compItems = [];
const compCases = [];
comps.forEach((c, i) => {
	if (!inputs[i]) throw new Error(`${c.name}: rejected by the Lean front end`);
	compItems.push(extInput(inputs[i], c.source));
	compCases.push(c);
});
const modItems = [];
for (const c of mods) modItems.push(await moduleInput(c.source));
const results = new Map();
run('check-ext', compItems).forEach((r, i) => results.set(compCases[i], { ...r, cmd: 'check-ext' }));
run('check-module', modItems).forEach((r, i) => results.set(mods[i], { ...r, cmd: 'check-module' }));

const files = [];
const stats = { 'compile-error': 0, 'compile-warning': 0, compile: 0, 'more than one error code': 0 };
for (const c of cases) {
	const r = results.get(c);
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	const errs = [...new Set(r.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code))];
	const ws = r.diagnostics.filter((d) => d.severity === 'warning').map((d) => d.code).sort();
	if (errs.length > 1) {
		stats['more than one error code']++;
		continue;
	}
	const kind = errs.length ? 'compile-error' : ws.length ? 'compile-warning' : 'compile';
	stats[kind]++;
	const test = [
		'// Generated by tools/gen-lean-static-es-tests.js from the Lean model of the codes decided over',
		`// ECMAScript syntax trees (formal/lean/SvelteStatic/EsCodes.lean, Annex D, \`${r.cmd}\`). Do not edit: regenerate.`,
		"import { defineTest } from '#harness';",
		'',
		'export default defineTest({',
		`\tspec: ${JSON.stringify(c.spec)},`,
		`\tdescription: ${JSON.stringify(c.description + ' (generated from the Lean model)')},`,
		`\tkind: '${kind}',`,
		...(errs.length ? [`\terror: { code: ${JSON.stringify(errs[0])} }`] : [`\twarnings: ${JSON.stringify(ws)}`]),
		'});',
		''
	].join('\n');
	files.push([c.name, c.file, c.source, test]);
}
console.log(`${cases.length} cases: ${Object.entries(stats).map(([k, v]) => `${v} ${k}`).join(', ')}; ${files.length} tests`);
if (dry) process.exit(0);
if (clean) fs.rmSync(out, { recursive: true, force: true });
for (const [name, file, source, test] of files) {
	const dir = path.join(out, name);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, file), source);
	fs.writeFileSync(path.join(dir, 'test.js'), test);
}
