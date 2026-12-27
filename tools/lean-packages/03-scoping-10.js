#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-03-scoping-10) for a rune name in the module
 * script that is the callee of a call, next to a store of its name
 * (store.sub.module-script-rune-callee), from the Lean model, by the functions that the theorems of
 * formal/lean/SvelteStatic/Pkg03Scoping10*.lean are about:
 *
 * - `svelte-model check-stores`: what every `$name` denotes, the mode, the errors and the warnings;
 * - `svelte-model check-codes`: `rune_invalid_usage` in legacy mode;
 * - `svelte-model pkg-04-state-03`: `state_referenced_locally`, which the reference reports for a read
 *   of a state variable, so that it shows that the call declares one.
 *
 * run-* are `runtime` tests. Every store holds a function that returns `store x` for `x`, so that the
 * text tells a call of the rune (`x`) from a call of the value of the store (`store x`). The text is
 * computed from what the model says that each call denotes.
 *
 * Not generated: a call in legacy mode that state.rune.invalid-usage does not reject, whose meaning is
 * implementation-defined; a store subscription that is an argument of a rune call in the module script,
 * or the first token of the script (Annex F).
 *
 *   node tools/lean-packages/03-scoping-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { codesInput, warningCodes } from '../lean-check/codes.js';
import { cpMap, esConverter, extInput } from '../lean-check/es.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const KEY = '90-formal-pkg-03-scoping-10';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

const CALLEE = 'store.sub.module-script-rune-callee';
const MODULE_SCRIPT = 'store.sub.module-script';
const CONFLICT = 'store.sub.rune-conflict';
const USAGE = 'state.rune.invalid-usage';

/** The module that the runtime tests import: stores with the names of runes. */
const STORES = `import { readable } from 'svelte/store';

const store = readable((x) => \`store \${x}\`);
export { store as state, store as derived, store as effect };
`;

/**
 * `calls`: for a runtime test, the calls whose text the component renders, in the order of the
 * output: [the text of the call in the source, its argument, the text if the call is one of the store
 * (`store ` and the argument if absent)]. `clicked`: the arguments after a click,
 * for the calls that are runes.
 * @typedef {{ name: string, spec: string[], description: string, source: string, options?: any,
 *   calls?: Array<[string, string, string?]>, clicked?: string[], local?: boolean }} Case
 */
/** @type {Case[]} */
const cases = [];
const RUNES = { runes: true };
const block = (/** @type {string} */ s, attrs = '') => `<script${attrs}>\n${s.trim().replace(/^(?=.)/gm, '\t')}\n</script>\n`;
const mod = (/** @type {string} */ s) => block(s, ' module');

// ---- the call is the rune ------------------------------------------------------------------------

cases.push(
	{
		name: 'run-state',
		spec: [CALLEE, CONFLICT],
		description: 'state variables of the module script, one of them in a class field, next to an imported store named state',
		source: `${mod(`
import { state } from './stores.js';
let count = $state(1);
class Box {
	value = $state(2);
}
const box = new Box();
export { state };
function add() {
	count += 10;
	box.value += 10;
}
`)}\n<button onclick={add}>{count}, {box.value}</button>\n`,
		options: RUNES,
		calls: [['$state(1)', '1'], ['$state(2)', '2']],
		clicked: ['11', '12']
	},
	{
		name: 'run-derived',
		spec: [CALLEE, CONFLICT],
		description: 'a derived of the module script next to imported stores named state and derived',
		source: `${mod(`
import { state, derived } from './stores.js';
let count = $state(1);
const same = $derived(count);
export { state, derived };
`)}\n<button onclick={() => (count += 10)}>{count}, {same}</button>\n`,
		options: RUNES,
		calls: [['$state(1)', '1'], ['$derived(count)', '1']],
		clicked: ['11', '11']
	},
	{
		name: 'run-instance-store',
		spec: [CALLEE, CONFLICT],
		description: 'a store of the instance script: a call in the module script is the rune, and calls in the instance script and in the template are calls of the value of the store',
		source: `${mod(`let count = $state(1);\nconst add = () => (count += 10);`)}\n${block(`
import { state } from './stores.js';
const text = $state(2);
`)}\n<button onclick={add}>{count}, {text}, {$state(3)}</button>\n`,
		options: RUNES,
		calls: [['$state(1)', '1'], ['$state(2)', '2'], ['$state(3)', '3']],
		clicked: ['11']
	},
	{
		name: 'run-function',
		spec: [CALLEE, CONFLICT],
		description: 'a call in a function of the module script, with the runes mode of the $props call of the instance script',
		source: `${mod(`
import { state } from './stores.js';
function counter() {
	let count = $state(1);
	return {
		get count() {
			return count;
		},
		add: () => (count += 10)
	};
}
export { state };
`)}\n${block(`let {} = $props();\nconst c = counter();`)}\n<button onclick={c.add}>{c.count}</button>\n`,
		calls: [['$state(1)', '1']],
		clicked: ['11']
	},
	{
		name: 'run-effect',
		spec: [CALLEE, CONFLICT],
		description: 'an effect that a function of the module script creates, next to an imported store named effect',
		source: `${mod(`
import { effect } from './stores.js';
let count = $state(1);
let seen = $state('');
function track() {
	$effect(() => {
		seen = \`seen \${count}\`;
	});
}
export { effect };
`)}\n${block('track();')}\n<button onclick={() => (count += 10)}>{count}, {seen}</button>\n`,
		options: RUNES,
		calls: [['$state(1)', '1'], ['$effect(', 'seen 1', '']],
		clicked: ['11', 'seen 11']
	},
	{
		name: 'run-typescript',
		spec: [CALLEE, CONFLICT],
		description: 'calls with type arguments and in TypeScript assertions',
		source: `${block(`
import { state, derived } from './stores.js';
let count: number = $state<number>(1);
const same = $derived<number>(count) as number;
export { state, derived };
`, ' module lang="ts"')}\n<button onclick={() => (count += 10)}>{count}, {same}</button>\n`,
		options: RUNES,
		calls: [['$state<number>(1)', '1'], ['$derived<number>(count)', '1']],
		clicked: ['11', '11']
	}
);

// ---- the call declares a state variable ----------------------------------------------------------

for (const [name, declaration, description] of [
	['import', "import state from './state.js';", 'an imported store'],
	['const', "import { writable } from 'svelte/store';\nexport const state = writable(1);", 'a constant'],
	['function', 'export function state() {}', 'a function'],
	['class', 'export class state {}', 'a class']
])
	cases.push({
		name: `variable-${name}`,
		spec: [CALLEE, CONFLICT],
		description: `the variable is a state variable, whose read is reported; the store name is declared by ${description}`,
		source: `${mod(`${declaration}\nlet count = $state(0);\nconsole.log(count);`)}\n${name === 'import' ? block('console.log(state);') : ''}`,
		options: RUNES,
		local: true
	});

// ---- the early errors of the runes ---------------------------------------------------------------

const ALL = ['state', 'derived', 'effect', 'props', 'bindable', 'inspect', 'host'];
const imports = (/** @type {string} */ s) => `import { ${ALL.filter((n) => s.includes(`$${n}`)).join(', ')} } from './stores.js';\n${s}`;
for (const [name, statement, description] of [
	['state-placement', 'console.log($state(0));', '$state as an argument'],
	['state-statement', '$state(0);', '$state as an expression statement'],
	['state-arguments', 'let x = $state(0, 1);', '$state with two arguments'],
	['state-spread', 'let x = $state(...[0]);', '$state with a spread argument'],
	['derived-placement', 'const f = () => $derived(1);', '$derived as the body of an arrow function'],
	['derived-arguments', 'let x = $derived();', '$derived without an argument'],
	['effect-placement', 'const x = $effect(() => {});', '$effect as an initializer'],
	['effect-arguments', '$effect();', '$effect without an argument'],
	['props', 'let { x } = $props();', '$props'],
	['bindable', 'let x = $bindable(0);', '$bindable'],
	['host', 'const x = $host();', '$host'],
	['host-arguments', 'const x = $host(1);', '$host with an argument'],
	['inspect-arguments', '$inspect();', '$inspect without an argument'],
	['inspect-with-arguments', '$inspect().with(console.log);', '$inspect without an argument before .with']
])
	cases.push({ name: `error-${name}`, spec: [CALLEE], description: `${description}, next to a store of that name`, source: mod(imports(statement)), options: RUNES });
cases.push({
	name: 'error-not-callee',
	spec: [CALLEE, MODULE_SCRIPT],
	description: 'the exception does not apply to $state.raw(0), whose callee is a member expression',
	source: mod("import state from './state.js';\nlet x = $state.raw(0);\nexport { state };"),
	options: RUNES
});

for (const [name, statement, description] of [
	['argument', 'console.log($state);', '$state as an argument of a call'],
	['new', 'const x = new $state(0);', '$state as the callee of a new expression'],
	['tag', 'const x = $state`0`;', '$state as a template tag'],
	['nested-argument', 'function f() { return [0].map($state); }', '$state as an argument of a call in a function']
])
	for (const [suffix, options, text] of /** @type {Array<[string, any, string]>} */ ([['', RUNES, 'in runes mode'], ['-legacy', { runes: false }, 'in legacy mode']]))
		cases.push({
			name: `error-${name}${suffix}`,
			spec: [CALLEE, MODULE_SCRIPT],
			description: `the exception does not apply to ${description}, ${text}`,
			source: mod(`import { state } from './stores.js';\n${statement}\nexport { state };`),
			options
		});

// ---- legacy mode ---------------------------------------------------------------------------------

for (const [name, declaration] of [
	['state', 'let x = $state(0);'],
	['derived', 'let x = $derived(1);'],
	['props', 'let { x } = $props();']
])
	for (const [suffix, options, text] of /** @type {Array<[string, any, string]>} */ ([['', undefined, 'without the option runes'], ['-false', { runes: false }, 'with runes: false']]))
		cases.push({ name: `legacy-${name}${suffix}`, spec: [CALLEE, USAGE], description: `a declaration by $${name}, next to a store of that name, ${text}`, source: mod(imports(declaration)), options });

// ---- the model -----------------------------------------------------------------------------------

/** Runs a command of the model on an array of inputs. @param {string} cmd @param {any[]} inputs @returns {any[]} */
const model = (cmd, inputs) => JSON.parse(execFileSync(BIN, [cmd], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

const converted = cases.map((c) => convert(c.source, c.options ?? {}));
const stores = model('check-stores', cases.map((c, i) => extInput(converted[i], c.source)));
const WARNINGS = warningCodes(ROOT);
const codes = model('check-codes', cases.map((c, i) => codesInput(converted[i], c.source, c.options ?? {}, { filename: 'main.svelte', warnings: WARNINGS })));
const trees = cases.filter((c) => c.local);
const localOut = model('pkg-04-state-03', trees.map((c) => {
	const ast = /** @type {any} */ (parse(c.source, { modern: true }));
	const { conv } = esConverter(cpMap(c.source));
	return {
		component: converted[cases.indexOf(c)].component,
		trees: [ast.module, ast.instance].flatMap((s) => (s ? s.content.body.map(conv) : [])),
		runes: c.options?.runes
	};
}));

const q = (/** @type {any} */ v) => JSON.stringify(v);
const codesOf = (/** @type {any} */ r, /** @type {string} */ severity) =>
	r.diagnostics.filter((/** @type {any} */ d) => d.severity === severity).map((/** @type {any} */ d) => d.code);

/** The text of the calls of a runtime test. @param {Case} c @param {any} r @param {string[]} [clicked] */
function text(c, r, clicked) {
	return (c.calls ?? [])
		.map(([call, argument, stored], i) => {
			const start = [...c.source.slice(0, c.source.indexOf(call))].length;
			const ref = r.references.find((/** @type {any} */ x) => (x.span.start ?? x.span[0]) === start);
			if (!ref) throw new Error(`${c.name}: no reference at ${call}`);
			if (ref.meaning.kind === 'rune') return clicked?.[i] ?? argument;
			if (ref.meaning.kind === 'store') return stored ?? `store ${argument}`;
			throw new Error(`${c.name}: ${call} is a ${ref.meaning.kind}`);
		})
		.join(', ');
}

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, i) => {
	const r = stores[i];
	for (const o of [r, codes[i]]) if (o.error) throw new Error(`${c.name}: ${o.error}`);
	if (!r.hypotheses.apart || !r.hypotheses.initsOk) throw new Error(`${c.name}: a hypothesis is false: ${q(r.hypotheses)}`);
	const errors = [...new Set([...codesOf(r, 'error'), ...codesOf(codes[i], 'error')])];
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const warnings = codesOf(r, 'warning');
	if (c.local) {
		const o = localOut[trees.indexOf(c)];
		if (o.error) throw new Error(`${c.name}: ${o.error}`);
		warnings.push(...codesOf(o, 'warning').filter((/** @type {string} */ w) => !warnings.includes(w)));
	}
	warnings.sort();
	if (c.calls && errors.length) throw new Error(`${c.name}: the model rejects a runtime test: ${errors}`);
	const kind = errors.length ? 'compile-error' : c.calls ? 'runtime' : warnings.length ? 'compile-warning' : 'compile';
	stats[errors[0] ?? kind] = (stats[errors[0] ?? kind] ?? 0) + 1;
	const fields = [`kind: '${kind}'`];
	if (c.options) fields.push(`compileOptions: { runes: ${c.options.runes} }`);
	if (errors.length) fields.push(`error: { code: '${errors[0]}' }`);
	else fields.push(`warnings: [${warnings.map((/** @type {string} */ w) => `'${w}'`).join(', ')}]`);
	if (c.calls) {
		// the variables of the module script keep their values between the modes
		fields.push(`modes: ['client']`, `html: '<button>${text(c, r)}</button>'`);
		fields.push(
			`test({ target, assert, flushSync }) {\n\t\ttarget.querySelector('button').click();\n\t\tflushSync();\n` +
				`\t\tassert.htmlEqual(target.innerHTML, '<button>${text(c, r, c.clicked)}</button>');\n\t}`
		);
		files.set(`${c.name}/stores.js`, STORES);
	}
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/03-scoping-10.js from the Lean model
// (formal/lean/SvelteStatic/Pkg03Scoping10*.lean, Annex D, \`check-stores\`). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${q(c.spec)},
	description: ${q(`${c.description} (generated from the Lean model)`)},
	${fields.join(',\n\t')}
});
`
	);
	files.set(`${c.name}/main.svelte`, c.source);
});

/** The files under a directory, relative to it. @param {string} dir @returns {string[]} */
const list = (dir) =>
	fs.existsSync(dir)
		? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((x) => x.isFile()).map((x) => path.relative(dir, path.join(x.parentPath, x.name)))
		: [];

if (check) {
	const problems = [];
	const present = new Set(list(OUT));
	for (const [f, content] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== content) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${cases.length} tests in ${KEY} are up to date`);
} else {
	const stale = list(OUT).filter((f) => !files.has(f));
	for (const [f, content] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), content);
	}
	console.log(`wrote ${cases.length} tests to ${path.relative(ROOT, OUT)}`);
	if (stale.length) console.log(`files that this script did not write (remove them by hand):\n${stale.join('\n')}`);
	console.table(stats);
}
