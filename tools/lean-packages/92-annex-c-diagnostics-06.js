#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-92-annex-c-diagnostics-06) for the error
 * `experimental_async_required` of `fork` and `hydratable` (sec-diagnostics-async-required) from the
 * Lean model of a runtime instance (formal/lean/SvelteAsync/Pkg92AnnexCDiagnostics06*.lean,
 * `svelte-model pkg-92-annex-c-diagnostics-06`):
 *
 * - off-*: calls in a runtime instance that has loaded no code compiled with `experimental.async`: in
 *   a module, in an effect, in the functions of other calls, and in a component while it is mounted,
 *   hydrated and rendered on the server;
 * - on-*: the same programs compiled with the option, in which the functions are called and later
 *   checks decide;
 * - load: calls before and after an async component is loaded, in a process of its own.
 *
 * A program is one list of operations, from which the model computes the log for each runtime, and
 * the generator writes the JavaScript. Each off-* and on-* test has a worker process of its own
 * (`isolate`), since async mode is a property of the runtime instance.
 *
 *   node tools/lean-packages/92-annex-c-diagnostics-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const KEY = '92-annex-c-diagnostics-06';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const FORK = 'diag.experimental_async_required.fork';
const HYDRATABLE = 'diag.experimental_async_required.hydratable';

/** An operation, in the JSON form of the command. @typedef {Record<string, any>} Op */
/** @typedef {{ logs: string[], warnings: string[], asyncMode: boolean, error?: string }} Result */

/** @param {any[]} programs @returns {Result[]} */
const run = (programs) => JSON.parse(execFileSync(BIN, [`pkg-${KEY}`], { input: JSON.stringify(programs), encoding: 'utf8' }));

// ---- the JavaScript of a program ---------------------------------------------------------------
/** The files that `load` operations name. @type {Map<string, string>} */
let loaded = new Map();

/** The statements of `ops`. In a component, `$effect` runs in the flush after the mount; elsewhere the
 * effect has a root of its own and runs at once.
 * @param {Op[]} ops @param {{ component: boolean }} o @param {string} indent @returns {string} */
const js = (ops, o, indent) =>
	ops
		.map((op) => {
			const inner = `${indent}\t`;
			/** @param {string} name @param {string} call @param {string} ok */
			const attempt = (name, call, ok) => `${indent}try {\n${call}\n${inner}console.log(${ok});\n${indent}} catch (e) {\n${inner}console.log('${name}', e);\n${indent}}`;
			if ('mark' in op) return `${indent}console.log('${op.mark}');`;
			if ('throw' in op) return `${indent}throw ${op.throw};`;
			if ('write' in op) return `${indent}s${op.write[0]} = ${op.write[1]};`;
			if ('read' in op) return `${indent}console.log(\`s${op.read}=\${s${op.read}}\`);`;
			if ('flush' in op) return `${indent}flushSync();`;
			if ('fork' in op) return attempt('fork', `${inner}fork(() => {\n${js(op.fork, o, `${inner}\t`)}\n${inner}});`, "'fork: ok'");
			if ('hydratable' in op) {
				const end = op.fn.some((/** @type {Op} */ x) => 'throw' in x) ? '' : `\n${inner}\treturn ${op.value};`;
				return attempt(op.hydratable, `${inner}const v = hydratable('${op.hydratable}', () => {\n${js(op.fn, o, `${inner}\t`)}${end}\n${inner}});`, `\`${op.hydratable}: \${v}\``);
			}
			if (op.within === 'effect') {
				const effect = (/** @type {string} */ i) => `${i}$effect(() => {\n${js(op.ops, o, `${i}\t`)}\n${i}});`;
				return o.component ? effect(indent) : `${indent}const stop = $effect.root(() => {\n${effect(inner)}\n${indent}});\n${indent}flushSync();\n${indent}stop();`;
			}
			if ('load' in op) {
				const text = `import { fork, hydratable } from 'svelte';\n\n`;
				loaded.set(op.file, op.load ? `<script module>\n\t${text}${js(op.ops, o, '\t')}\n</script>\n` : `${text}${js(op.ops, o, '')}\n`);
				return `${indent}await import('./${op.file}');`;
			}
			throw new Error(`unknown operation ${JSON.stringify(op)}`);
		})
		.join('\n');

// ---- the programs ------------------------------------------------------------------------------
/** The calls that both kinds of tests make, with functions whose calls would be seen in the log. */
const CALLS = [
	{ write: [0, 1] },
	{ fork: [{ mark: 'in fork' }, { write: [0, 2] }, { fork: [{ mark: 'in inner fork' }] }, { hydratable: 'a', value: 1, fn: [{ mark: 'in a' }] }] },
	{ read: 0 },
	{ hydratable: 'b', value: 2, fn: [{ mark: 'in b' }, { fork: [{ mark: 'in fork in b' }] }, { hydratable: 'c', value: 3, fn: [{ mark: 'in c' }] }] },
	{ hydratable: 'd', value: 0, fn: [{ mark: 'in d' }, { throw: 4 }] },
	{ fork: [{ mark: 'in failing fork' }, { write: [0, 5] }, { throw: 6 }] },
	{ read: 0 }
];
const EFFECT = { within: 'effect', ops: [{ mark: 'effect' }, { fork: [{ mark: 'in fork in effect' }] }, { hydratable: 'e', value: 7, fn: [{ mark: 'in e' }] }] };
const MODULE = [...CALLS, { flush: true }, { fork: [{ mark: 'in fork after flush' }] }, EFFECT];
const COMPONENT = [...CALLS, EFFECT];
const PROBE = (/** @type {string} */ n) => [{ fork: [{ mark: `in fork ${n}` }] }, { hydratable: n, value: 1, fn: [{ mark: `in ${n}` }] }];
const LOAD = [...PROBE('before'), { load: false, file: 'plain.js', ops: PROBE('plain') }, ...PROBE('between'), { load: true, file: 'Async.svelte', ops: PROBE('async') }, ...PROBE('after')];

// ---- the tests ---------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
const json = (/** @type {unknown} */ v) => JSON.stringify(v);
const HEADER = [`// Generated by tools/lean-packages/${KEY}.js from the Lean model of async mode`, '// (formal/lean/SvelteAsync/Pkg92AnnexCDiagnostics06.lean, Annex D). Do not edit: regenerate.'];
const READ = [
	'/** The log as texts: a call that threw logged its name and the exception, of which the code, or a thrown number, is compared. */',
	'const texts = (logs) =>',
	'\tlogs.map((l) => (Array.isArray(l) ? `${l[0]}: !${typeof l[1] === \'number\' ? l[1] : /\\b(experimental_async_required|fork_timing|lifecycle_function_unavailable|server_context_required|hydratable_missing_but_required)\\b/.exec(l[1]?.message)?.[1]}` : l));'
];
/** @param {Record<string, Result>} results by mode */
const expected = (results) => ['/** What the model computes for each mode. */', 'const expected = {', Object.entries(results).map(([m, r]) => `\t${m}: [\n${r.logs.map((l) => `\t\t${json(l)}`).join(',\n')}\n\t]`).join(',\n'), '};'];
const checked = (/** @type {Result} */ r) => {
	if (r.error) throw new Error(`the program throws ${r.error}`);
	return r;
};
const options = (/** @type {boolean} */ dev, /** @type {boolean} */ async) => json({ dev, experimental: { async } });

for (const async of [false, true])
	for (const dev of [false, true]) {
		const suffix = dev ? '-dev' : '';
		const what = async ? 'With experimental.async' : 'Without experimental.async';
		const then = async ? 'fork and hydratable are available, and their functions are called unless a later check fails' : 'fork (client) and hydratable (both runtimes) throw experimental_async_required and do not call their functions';
		// a component compiled with the option puts the runtime in async mode when it is loaded; whether a
		// module alone does is implementation-defined, so the module tests import a component
		const program = (/** @type {Op[]} */ ops) => (async ? [{ load: true, ops: [] }, ...ops] : ops);

		// the programs in async mode differ in development mode only when a component hydrates
		if (!(async && dev)) {
			const [client, server] = run(['client', 'server'].map((side) => ({ side, dev, ops: program(MODULE) }))).map(checked);
			const dir = `${async ? 'on' : 'off'}-module${suffix}`;
			files.set(`${dir}/main.svelte.js`, `import { flushSync, fork, hydratable } from 'svelte';\n${async ? "import './Async.svelte';\n" : ''}\nlet s0 = $state.raw(0);\n\nexport function run() {\n${js(MODULE, { component: false }, '\t')}\n}\n`);
			if (async) files.set(`${dir}/Async.svelte`, '<p>x</p>\n');
			files.set(
				`${dir}/test.js`,
				[
					...HEADER,
					"import { defineTest } from '#harness';",
					'',
					...READ,
					'',
					...expected({ client, server }),
					'',
					'export default defineTest({',
					`\tspec: ${json([FORK, HYDRATABLE])},`,
					`\tdescription: ${json(`${what}, ${then}: calls in a function of a module, in an effect, and in the functions of other calls, outside a render${dev ? ', in development mode' : ''} (expected log computed by the Lean model)`)},`,
					"\tkind: 'runtime',",
					"\tlevel: 'diagnostic',",
					'\tisolate: true,',
					`\tcompileOptions: ${options(dev, async)},`,
					'\ttest({ module, logs, assert }) {',
					'\t\tmodule.run();',
					'\t\tassert.deepEqual(texts(logs), expected.client);',
					'\t},',
					'\ttestServer({ module, logs, assert }) {',
					'\t\tmodule.run();',
					'\t\tassert.deepEqual(texts(logs), expected.server);',
					'\t}',
					'});',
					''
				].join('\n')
			);
		}

		const [client, server, hydrate] = run([
			{ side: 'client', dev, place: 'mount', ops: COMPONENT },
			{ side: 'server', dev, place: async ? 'await' : 'render', ops: COMPONENT },
			{ side: 'client', dev, place: 'hydrate', ops: COMPONENT }
		].map(({ place, ops, ...p }) => ({ ...p, ops: program([{ within: place, ops }]) }))).map(checked);
		if (client.warnings.length) throw new Error('warnings of a mount');
		const dir = `${async ? 'on' : 'off'}-component${suffix}`;
		files.set(`${dir}/main.svelte`, `<svelte:options runes />\n\n<script>\n\timport { fork, hydratable } from 'svelte';\n\n\tlet s0 = $state.raw(0);\n\n${js(COMPONENT, { component: true }, '\t')}\n</script>\n\n<p>x</p>\n`);
		files.set(
			`${dir}/test.js`,
			[
				...HEADER,
				"import { defineTest } from '#harness';",
				'',
				...READ,
				'',
				...expected({ client, server, hydrate }),
				'',
				'export default defineTest({',
				`\tspec: ${json([FORK, HYDRATABLE])},`,
				`\tdescription: ${json(`${what}, ${then}: calls in a component while it is mounted, hydrated or rendered on the server, and in its effect${dev ? ', in development mode' : ''} (expected log computed by the Lean model${async ? '; the harness does not run the script of the head, so a hydrating component finds no key' : ''})`)},`,
				"\tkind: 'runtime',",
				"\tlevel: 'diagnostic',",
				'\tisolate: true,',
				`\tcompileOptions: ${options(dev, async)},`,
				"\thtml: '<p>x</p>',",
				`\truntimeWarnings: { hydrate: ${json(hydrate.warnings)} },`,
				'\ttest({ mode, logs, assert }) {',
				'\t\tassert.deepEqual(texts(logs), expected[mode]);',
				'\t},',
				'\ttestServer({ logs, assert }) {',
				'\t\tassert.deepEqual(texts(logs), expected.server);',
				'\t}',
				'});',
				''
			].join('\n')
		);
	}

{
	const [client, server] = run(['client', 'server'].map((side) => ({ side, dev: false, ops: LOAD }))).map(checked);
	if (!client.asyncMode || !server.asyncMode) throw new Error('the program of load does not end in async mode');
	loaded = new Map();
	files.set('load/program.js', `// Runs in a new process. A plain module: the compiler does not see it.\nimport { fork, hydratable } from 'svelte';\n\n${js(LOAD, { component: false }, '')}\n`);
	for (const [f, text] of loaded) files.set(`load/${f}`, text);
	files.set('load/main.svelte.js', "// Locates the implementation under test and the program, whose imports are compiled for this graph.\nexport const runtime = import.meta.resolve('svelte');\nexport const program = import.meta.resolve('./program.js');\n");
	files.set(
		'load/child.js',
		`// Runs the program at argv[2] with the runtime package that has the module argv[3], and prints its log.
// argv[4] is the URL of jsdom, for the client runtime: loading a component needs a window.
import { registerHooks } from 'node:module';
import { existsSync, readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

let dir = dirname(fileURLToPath(process.argv[3]));
while (!existsSync(join(dir, 'package.json')) || !JSON.parse(readFileSync(join(dir, 'package.json'), 'utf8')).exports) {
	if (dirname(dir) === dir) throw new Error('package not found');
	dir = dirname(dir);
}
const file = join(dir, 'package.json');
const parentURL = pathToFileURL(file).href;
const { name } = JSON.parse(readFileSync(file, 'utf8'));
registerHooks({
	resolve: (specifier, context, next) => (specifier === 'svelte' || specifier.startsWith('svelte/') ? next(name + specifier.slice(6), { ...context, parentURL }) : next(specifier, context)),
	load: (url, context, next) => next(url, new URL(url).pathname.endsWith('.svelte') ? { ...context, format: 'module' } : context)
});

if (process.argv[4]) {
	const { JSDOM } = await import(process.argv[4]);
	const { window } = new JSDOM('<!doctype html>');
	for (const key of Object.getOwnPropertyNames(window)) if (!(key in globalThis)) globalThis[key] = window[key];
	Object.assign(globalThis, { window, document: window.document });
}

const logs = [];
const { log } = console;
console.log = (...args) => logs.push(args.length === 1 ? args[0] : [args[0], typeof args[1] === 'number' ? args[1] : { message: args[1]?.message }]);
await import(process.argv[2]);
log(JSON.stringify(logs));
`
	);
	files.set(
		'load/test.js',
		[
			...HEADER,
			"import { defineTest } from '#harness';",
			"import { execFileSync } from 'node:child_process';",
			"import { fileURLToPath } from 'node:url';",
			'',
			...READ,
			'',
			...expected({ client, server }),
			'',
			'/** The log of the program in a new process, which starts with a runtime that has loaded nothing. */',
			'function log({ runtime, program }, conditions, ...dom) {',
			"\tconst [url, lib] = [program, runtime].map((u) => Object.assign(new URL(u), { search: '' }).href);",
			"\tconst child = fileURLToPath(new URL('./child.js', import.meta.url));",
			"\tconst out = execFileSync(process.execPath, [...conditions.map((c) => `--conditions=${c}`), child, url, lib, ...dom], { encoding: 'utf8' });",
			'\treturn texts(JSON.parse(out));',
			'}',
			'',
			'export default defineTest({',
			`\tspec: ${json([FORK, HYDRATABLE])},`,
			`\tdescription: ${json('fork (client) and hydratable (both runtimes) throw experimental_async_required, without calling their functions, until a component compiled with experimental.async is loaded, also after a module that is not compiled with it is loaded; from then on, also in the module script of that component and in modules without the option, they do not (expected log computed by the Lean model; a new process, because async mode is a property of the runtime instance)')},`,
			"\tkind: 'runtime',",
			"\tlevel: 'diagnostic',",
			`\tcompileOptions: ${options(false, true)},`,
			'\ttest({ module, assert }) {',
			"\t\tassert.deepEqual(log(module, ['browser', 'production'], import.meta.resolve('jsdom')), expected.client);",
			'\t},',
			'\ttestServer({ module, assert }) {',
			"\t\tassert.deepEqual(log(module, ['production']), expected.server);",
			'\t}',
			'});',
			''
		].join('\n')
	);
}
const count = [...files.keys()].filter((f) => f.endsWith('/test.js')).length;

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
	console.log(`90-formal-pkg-${KEY}: ${count} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`90-formal-pkg-${KEY}: ${count} tests`);
}
