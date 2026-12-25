#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-06-props-02) for the argument, spread and
 * duplicate errors of the runes of chapter 06 from the Lean model
 * (formal/lean/SvelteStatic/Pkg06Props02.lean, `svelte-model check-rune-calls`, the functions
 * `checkCalls` and `checkModuleCalls` that the theorems of Pkg06Props02Reqs.lean are about).
 *
 * The input is that of `check-placement` (tools/lean-packages/06-props-01.js): the abstract syntax,
 * the syntax oracle and the ECMAScript syntax trees. The expected outcome is what the command reports.
 * A case in which the model reports more than one code is an error of this script: the specification
 * does not order those codes, so a test could not name one. The script also fails if the codes that
 * the syntax oracle gives are not those of the trees, or if a tree is not well-formed (`TreesWF`, `Shaped`, the hypotheses of the theorems).
 *
 *   node tools/lean-packages/06-props-02.js           write the tests
 *   node tools/lean-packages/06-props-02.js --check   compare them with the suite
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput, optValue, warningCodes } from '../lean-check/codes.js';
import { extInput, moduleInput } from '../lean-check/es.js';
import { sideTable, moduleSideTable } from '../lean-check/unified.js';
import { BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '06-props-02';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

const DUPLICATE = 'props.early.duplicate';
const ARGUMENTS = 'props.early.arguments';
const SPREAD = 'props.early.spread';
const FIRST = 'props.early.spread-precedence';
const ID_DUPLICATE = 'props.id.early.duplicate';
const ID = 'props.id.early.arguments';
const BINDABLE = 'bindable.early.arguments';
const HOST = 'host.early.arguments';
const INSPECT = 'inspect.early.arguments';
const WITH = 'inspect.with.early.arguments';
const TRACE = 'inspect.trace.early.arguments';

/** @typedef {{ name: string, source: string, module?: boolean, options?: any, spec: string[], description: string }} Case */
/** @type {Case[]} */
const cases = [];

/** @param {string} code */
const indent = (code) => code.split('\n').map((l) => (l ? `\t${l}` : l)).join('\n');
/** @param {string} code */
const script = (code) => `<script>\n${indent(code)}\n</script>\n`;
/** @param {string} code */
const moduleScript = (code) => `<script module>\n${indent(code)}\n</script>\n`;

/** @param {string} name @param {string[]} spec @param {string} code @param {string} description @param {Partial<Case>} [more] */
const instance = (name, spec, code, description, more) =>
	cases.push({ name, spec, source: script(code), description, ...more });
/** @param {string} name @param {string[]} spec @param {string} code @param {string} description */
const inModuleScript = (name, spec, code, description) =>
	cases.push({ name, spec, source: moduleScript(code), description: `${description}, in the module script` });
/** @param {string} name @param {string[]} spec @param {string} source @param {string} description */
const template = (name, spec, source, description) =>
	cases.push({ name, spec, source: source + '\n', options: { runes: true }, description: `${description}, in the template` });
/** @param {string} name @param {string[]} spec @param {string} code @param {string} description */
const svelteModule = (name, spec, code, description) =>
	cases.push({ name, spec, source: code + '\n', module: true, description: `${description}, in a Svelte module` });

const CE = { options: { customElement: true } };

// ---- $props() ----------------------------------------------------------------------------------
instance('props-argument', [ARGUMENTS], 'let { a } = $props(undefined);', '$props() with an argument');
instance('props-spread', [SPREAD, FIRST], 'let { a } = $props(...[]);', '$props() with a spread argument');
instance('props-spread-second', [SPREAD, FIRST], 'let { a } = $props(1, ...[]);', '$props() with a spread argument after another argument');
instance('props-spread-misplaced', [FIRST, SPREAD], 'function f() {\n\treturn $props(...[]);\n}', '$props() with a spread argument in a function');
inModuleScript('props-spread-module-script', [FIRST, SPREAD], 'const p = $props(...[]);', '$props() with a spread argument');
template('props-spread-template', [FIRST, SPREAD], '<p>{$props(...[])}</p>', '$props() with a spread argument');
svelteModule('props-spread-svelte-module', [FIRST, SPREAD], 'export const p = $props(...[]);', '$props() with a spread argument');
instance('props-spread-optional', [FIRST, SPREAD], 'let { a } = $props?.(...[]);', 'the optional call $props?.() with a spread argument');
instance('props-spread-before-id', [SPREAD, FIRST], 'let { a } = $props(...[]);\nconst id = $props.id();', '$props() with a spread argument before a $props.id() call');
instance('props-duplicate', [DUPLICATE], 'let { a } = $props();\nlet { b } = $props();', 'two $props() declarations');
instance('props-duplicate-declarators', [DUPLICATE], 'let { a } = $props(), b = 1, c = $props();', 'two $props() calls in one declaration');
instance('props-duplicate-unbraced', [DUPLICATE], 'if (Math.random() < 2) var { a } = $props();\nl: var b = $props();', 'two $props() declarations in statements without a block');
instance('props-duplicate-spread', [FIRST, DUPLICATE], 'let { a } = $props();\nlet { b } = $props(...[]);', 'a second $props() call with a spread argument');
instance('props-and-id', [DUPLICATE, ID_DUPLICATE, ARGUMENTS, ID, SPREAD, FIRST], 'const id = $props.id();\nlet { a } = $props();', 'one $props.id() call and one $props() call, without arguments');
instance('declared-names', [DUPLICATE, ARGUMENTS, SPREAD, INSPECT, HOST], 'function f($props, $host, $inspect) {\n\treturn [$props(1), $props(...[]), $props(), $host(1), $inspect()];\n}', 'calls of parameters with the names of runes, which are not rune calls');

// ---- $props.id() -------------------------------------------------------------------------------
instance('id-argument', [ID], "const id = $props.id('a');", '$props.id() with an argument');
instance('id-spread', [ID, FIRST], 'const id = $props.id(...[]);', '$props.id() with a spread argument');
instance('id-spread-misplaced', [FIRST, ID], 'const { id } = $props.id(1, ...[]);', '$props.id() with a spread argument after another argument, as the initializer of a pattern');
template('id-spread-template', [FIRST, ID], '<p>{$props.id(...[])}</p>', '$props.id() with a spread argument');
svelteModule('id-spread-svelte-module', [FIRST, ID], 'export const id = $props.id(...[]);', '$props.id() with a spread argument');
instance('id-duplicate', [ID_DUPLICATE], 'const a = $props.id();\nconst b = $props.id();', 'two $props.id() declarations');
instance('id-duplicate-around-props', [ID_DUPLICATE], 'const a = $props.id(), p = $props(), b = $props.id();', 'two $props.id() calls with a $props() call between them');
instance('id-duplicate-spread', [FIRST, ID_DUPLICATE], 'const a = $props.id();\nconst b = $props.id(...[]);', 'a second $props.id() call with a spread argument');

// ---- $bindable() -------------------------------------------------------------------------------
instance('bindable-arguments', [BINDABLE], 'let { a = $bindable(1, 2) } = $props();', '$bindable() with two arguments');
instance('bindable-spread-both', [BINDABLE, SPREAD, FIRST], 'let { a = $bindable(...[]) } = $props(...[]);', '$bindable() with a spread argument in a declaration whose $props() call has one too');
instance('bindable-spread', [BINDABLE, FIRST], 'let { a = $bindable(...[]) } = $props();', '$bindable() with a spread argument');
instance('bindable-spread-second', [BINDABLE, FIRST], 'let { a = $bindable(1, ...[]) } = $props();', '$bindable() with a spread argument after another argument');
instance('bindable-spread-misplaced', [FIRST, BINDABLE], 'let a = $bindable(...[]);', '$bindable() with a spread argument as the initializer of a declaration');
template('bindable-spread-template', [FIRST, BINDABLE], '<p>{$bindable(...[])}</p>', '$bindable() with a spread argument');
svelteModule('bindable-spread-svelte-module', [FIRST, BINDABLE], 'export const a = $bindable(...[]);', '$bindable() with a spread argument');
instance('bindable-accepted', [BINDABLE], 'let { a = $bindable(), b = $bindable(1), c = $bindable([1, 2]) } = $props();', '$bindable() without an argument and with one argument');

// ---- $host() -----------------------------------------------------------------------------------
instance('host-argument', [HOST], 'const h = $host(1);', '$host() with an argument in a component with the customElement option', CE);
instance('host-argument-no-custom-element', [HOST], 'const h = $host(1);', '$host() with an argument in a component that is not a custom element');
instance('host-spread', [HOST, FIRST], 'const h = $host(...[]);', '$host() with a spread argument in a component with the customElement option', CE);
instance('host-spread-no-custom-element', [FIRST, HOST], 'const h = $host(1, ...[]);', '$host() with a spread argument after another argument in a component that is not a custom element');
inModuleScript('host-argument-module-script', [HOST], 'export const h = () => $host(1);', '$host() with an argument');
inModuleScript('host-spread-module-script', [FIRST, HOST], 'export const h = () => $host(...[]);', '$host() with a spread argument');
svelteModule('host-argument-svelte-module', [HOST], 'export const h = $host(1);', '$host() with an argument');
svelteModule('host-spread-svelte-module', [FIRST, HOST], 'export const h = $host(...[]);', '$host() with a spread argument');
instance('host-accepted', [HOST], 'const h = $host();', '$host() without an argument in a component with the customElement option', CE);

// ---- $inspect() --------------------------------------------------------------------------------
instance('inspect-none', [INSPECT], '$inspect();', '$inspect() without an argument');
instance('inspect-none-nested', [INSPECT], 'const f = () => [$inspect()];', '$inspect() without an argument as an array element in an arrow function');
instance('inspect-none-with', [INSPECT, WITH], '$inspect().with(console.log);', '$inspect().with(callback) without an argument of $inspect');
inModuleScript('inspect-none-module-script', [INSPECT], '$inspect();', '$inspect() without an argument');
template('inspect-none-template', [INSPECT], '<p>{$inspect()}</p>', '$inspect() without an argument');
svelteModule('inspect-none-svelte-module', [INSPECT], '$inspect();', '$inspect() without an argument');
cases.push({
	name: 'inspect-accepted',
	spec: [INSPECT, WITH],
	source:
		moduleScript('$inspect(1);\nexport const m = $inspect(1).with(console.log);') +
		'\n' +
		script(
			[
				'$inspect(1, 2);',
				'$inspect(...[]);',
				'$inspect(...[]).with(console.log);',
				'const a = $inspect(1), b = [$inspect(1), { c: $inspect(1) }];',
				'function f(p = $inspect(1)) {',
				'\tif ($inspect(1)) return $inspect(p).with(console.log);',
				'\tfor ($inspect(1); ; ) throw $inspect(1);',
				'}',
				'class C {',
				'\tx = $inspect(1);',
				'\tstatic {',
				'\t\t$inspect(1);',
				'\t}',
				'}'
			].join('\n')
		) +
		'\n<p title={$inspect(1)} onclick={() => $inspect(1).with(console.log)}>{$inspect(...[])}</p>\n',
	description: '$inspect() with arguments and with spread arguments, with and without .with(callback), in many positions'
});
svelteModule('inspect-accepted-svelte-module', [INSPECT, WITH], '$inspect(1);\nexport const a = $inspect(...[]).with(console.log);', '$inspect() with an argument and with a spread argument');

instance('inspect-none-optional', [INSPECT], '$inspect?.();', 'the optional call $inspect?.() without an argument');
instance('inspect-none-with-two', [INSPECT, WITH], '$inspect().with(console.log, 1);', '$inspect().with() without an argument of $inspect and with two arguments of with');
instance('inspect-other-members', [INSPECT, WITH], "$inspect(1).with(console.log).with();\n$inspect(1).foo();\n$inspect(1)['with']();", 'calls of members that are not the with of $inspect, without an argument');
instance('inspect-none-other-member', [INSPECT], '$inspect().foo();', '$inspect() without an argument as the object of a member that is not with');
cases.push({
	name: 'inspect-accepted-template',
	spec: [INSPECT],
	source: '{#if $inspect(1)}{@const y = $inspect(2)}{@html $inspect(y)}{/if}\n{#each [1] as z ($inspect(z))}<p class:a={$inspect(z)} style:color={$inspect(z)} {...{ b: $inspect(z) }}></p>{/each}\n{#key $inspect(1)}{#snippet s(q = $inspect(1))}{q}{/snippet}{@render s($inspect(1))}{/key}\n',
	options: { runes: true },
	description: '$inspect() with an argument in blocks, tags, directives and a spread attribute of the template'
});
instance('inspect-store', [INSPECT], 'const inspect = { subscribe: (f) => (f(() => 1), () => {}) };\nconst v = $inspect();', 'a call of the store subscription $inspect, which is not a rune call', { options: { runes: true } });

// ---- $inspect().with() -------------------------------------------------------------------------
instance('with-none', [WITH], '$inspect(1).with();', '$inspect(value).with() without an argument');
instance('with-two', [WITH], '$inspect(1).with(console.log, 1);', '$inspect(value).with() with two arguments');
instance('with-spread', [WITH], '$inspect(1).with(...[]);', '$inspect(value).with() with a spread argument');
instance('with-spread-both', [WITH], '$inspect(...[]).with(...[]);', '$inspect().with() with a spread argument of both calls');
instance('with-optional', [WITH], '$inspect(1)?.with();', '$inspect(value)?.with() without an argument');
template('with-none-template', [WITH], '<p>{$inspect(1).with()}</p>', '$inspect(value).with() without an argument');
svelteModule('with-two-svelte-module', [WITH], 'export const a = $inspect(1).with(console.log, 1);', '$inspect(value).with() with two arguments');
svelteModule('with-spread-svelte-module', [WITH], '$inspect(1).with(...[]);', '$inspect(value).with() with a spread argument');

// ---- $inspect.trace() --------------------------------------------------------------------------
instance('trace-two', [TRACE], "function f() {\n\t$inspect.trace('a', 'b');\n}", '$inspect.trace() with two arguments');
instance('trace-spread', [TRACE, FIRST], 'function f() {\n\t$inspect.trace(...[]);\n}', '$inspect.trace() with a spread argument');
instance('trace-spread-second', [TRACE, FIRST], "function f() {\n\t$inspect.trace('a', ...[]);\n}", '$inspect.trace() with a spread argument after another argument');
instance('trace-spread-misplaced', [FIRST, TRACE], '$inspect.trace(...[]);', '$inspect.trace() with a spread argument at the top level');
instance('trace-spread-generator', [FIRST, TRACE], 'function* f() {\n\t$inspect.trace(...[]);\n}', '$inspect.trace() with a spread argument in a generator');
template('trace-spread-template', [FIRST, TRACE], '<p>{$inspect.trace(...[])}</p>', '$inspect.trace() with a spread argument');
svelteModule('trace-two-svelte-module', [TRACE], "export function f() {\n\t$inspect.trace('a', 'b');\n}", '$inspect.trace() with two arguments');
svelteModule('trace-spread-svelte-module', [FIRST, TRACE], '$inspect.trace(...[]);', '$inspect.trace() with a spread argument at the top level');
instance('trace-spread-optional', [FIRST, TRACE], 'function f() {\n\t$inspect.trace?.(...[]);\n}', 'the optional call $inspect.trace?.() with a spread argument');
instance('trace-accepted', [TRACE], "function f() {\n\t$inspect.trace();\n}\nfunction g() {\n\t$inspect.trace('a');\n}", '$inspect.trace() without an argument and with one argument');

// ---- the model ---------------------------------------------------------------------------------
const warnings = warningCodes(ROOT);
const components = cases.filter((c) => !c.module);
/** @type {Map<Case, any>} */
const inputs = new Map();
for (const c of components) {
	const converted = convert(c.source, c.options ?? {});
	const x = extInput(codesInput(converted, c.source, c.options ?? {}, { filename: 'main.svelte', warnings }), c.source);
	inputs.set(c, { ...x, side: sideTable(c.source) });
}
for (const c of cases.filter((c) => c.module))
	inputs.set(c, {
		...(await moduleInput(c.source)),
		side: await moduleSideTable(c.source),
		compileOptions: optValue({ filename: 'main.svelte.js', generate: 'client', dev: false }, 'main.svelte.js'),
		filtered: []
	});

const outs = JSON.parse(
	execFileSync(BIN, ['check-rune-calls'], { input: JSON.stringify(cases.map((c) => inputs.get(c))), encoding: 'utf8', maxBuffer: 1 << 29 })
);

// the codes of `decided` (Pkg06Props02.lean); those of the second line never apply to a call of these runes
const DECIDED = new Set([
	'rune_invalid_spread', 'rune_invalid_arguments', 'rune_invalid_arguments_length', 'props_duplicate',
	'state_invalid_placement', 'effect_invalid_placement', 'rune_invalid_computed_property', 'rune_invalid_name', 'rune_missing_parentheses', 'rune_removed', 'rune_renamed'
]);
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	if (!r.treesShaped) throw new Error(`${c.name}: the syntax trees do not have the shape of ECMAScript (Shaped)`);
	if (!r.treesWellFormed) throw new Error(`${c.name}: the syntax trees are not well-formed (TreesWF)`);
	const at = (/** @type {any[]} */ ds) => ds.filter((d) => DECIDED.has(d.code)).map((d) => `${d.code}@${d.span.start}:${d.span.stop}`).sort().join();
	if (at(r.diagnostics) !== at(r.oracle))
		throw new Error(`${c.name}: from the trees ${at(r.diagnostics)}, from the oracle ${at(r.oracle)}`);
	const errors = [...new Set(r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code))];
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const outcome = errors[0] ?? 'compile';
	stats[outcome] = (stats[outcome] ?? 0) + 1;
	const options = c.options ? `\tcompileOptions: ${JSON.stringify(c.options)}` : '';
	const lines = errors.length
		? [`\tkind: 'compile-error'`, options, `\terror: { code: '${errors[0]}' }`]
		: [`\tkind: 'compile'`, options];
	files.set(`${c.name}/${c.module ? 'main.svelte.js' : 'main.svelte'}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the calls of the runes of chapter 06\n` +
			`// (formal/lean/SvelteStatic/Pkg06Props02.lean, Annex D, \`check-rune-calls\`). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n${lines.filter(Boolean).join(',\n')}\n});\n`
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
