#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-10) for the exports of the public
 * modules (sec-conformance-runtime-exports) from the Lean model of SvelteStdlib/Pkg00Front10.lean:
 * the command `svelte-model runtime-exports`, which runs `typeofExport` and `namespaceOf`, the
 * functions that the theorems are about.
 *
 * One test for each profile of the table, since an implementation provides only the exports of the
 * profiles it claims, and one for the other public modules of the core profile. Each compares
 * `typeof` of every export with the model, in the client and in the server runtime.
 *
 * Before it writes, the generator compares
 * - the table of the model with the table in the text of the clause;
 * - the module graph and the conditional exports of the package with the files of the reference
 *   (lib/runtime-graph.js), so the transcription cannot drift;
 * - the names and types of all exports of the 13 modules with those that Node.js gives, in a process
 *   for each of several lists of conditions, since the theorems hold for all lists.
 *
 *   node tools/lean-packages/00-front-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { graph, packageExports } from './lib/runtime-graph.js';

const NAME = '90-formal-pkg-00-front-10';
const SCRIPT = 'tools/lean-packages/00-front-10.js';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite', NAME);
const SRC = path.join(ROOT, 'node_modules/svelte/src');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const model = (/** @type {any} */ input) => {
	const o = JSON.parse(execFileSync(BIN, ['runtime-exports'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 26 }));
	if (o.error) throw new Error(o.error);
	return o;
};

const same = (/** @type {string} */ what, /** @type {any} */ actual, /** @type {any} */ real) => {
	if (JSON.stringify(actual) !== JSON.stringify(real)) throw new Error(`${what}: the model has\n${JSON.stringify(actual)}\nand not\n${JSON.stringify(real)}`);
};

// ---- the table of the model is that of the clause ------------------------------------------------------

/** @type {[string, string[], string][]} */
const table = model({ table: true });
const clause = fs.readFileSync(path.join(ROOT, 'spec/00-front/02-conformance.md'), 'utf8').split('{#sec-conformance-runtime-exports}')[1].split('\n## ')[0];
const quoted = (/** @type {string} */ s) => [...s.matchAll(/`([^`]+)`/g)].map((m) => m[1]);
same(
	'the table of sec-conformance-runtime-exports',
	table,
	clause.split('\n').filter((l) => l.startsWith('| `')).map((l) => {
		const [, module, names, profile] = l.split('|').map((c) => c.trim());
		return [quoted(module)[0], quoted(names), profile];
	})
);

// ---- the graph and the package are those of the reference ----------------------------------------------

const exports_ = model({ exports: true });
const specifiers = exports_.map((/** @type {any[]} */ e) => e[0]);
same('the exports of the package', exports_, packageExports(SRC, specifiers));
const roots = exports_.flatMap((/** @type {any[]} */ e) => e[1].filter((/** @type {string[]} */ [c]) => c !== 'types').map((/** @type {string[]} */ [, f]) => f));
same('the module graph', model({ graph: true }), graph(SRC, roots));

// ---- the namespaces are those that Node.js gives -------------------------------------------------------

// The condition `browser` needs window.matchMedia (svelte/motion creates a MediaQuery).
const PROBE = `globalThis.window = globalThis;
globalThis.matchMedia = (media) => Object.assign(new EventTarget(), { media, matches: false });
const out = [];
for (const s of ${JSON.stringify(specifiers)}) out.push(Object.entries(await import(s)).map(([k, v]) => [k, typeof v]));
console.log(JSON.stringify(out));`;
for (const conditions of [[], ['browser'], ['worker'], ['svelte-custom-renderer'], ['worker', 'browser'], ['development'], ['browser', 'production']]) {
	const { names } = model({ conditions, types: [], names: specifiers });
	const pairs = names.map((/** @type {string[]} */ l, /** @type {number} */ i) => l.sort().map((x) => [specifiers[i], x]));
	const { types } = model({ conditions, types: pairs.flat(), names: [] });
	const flags = conditions.flatMap((c) => ['--conditions', c]);
	const real = JSON.parse(execFileSync(process.execPath, [...flags, '--input-type=module', '-e', PROBE], { cwd: ROOT, encoding: 'utf8' }));
	let i = 0;
	same(`the namespaces for the conditions [${conditions}]`, pairs.map((/** @type {string[][]} */ l) => l.map(([, x]) => [x, types[i++]])), real);
}

// ---- cases --------------------------------------------------------------------------------------

/** The lists of conditions of the harness (tests/harness/hooks.js). */
const CLIENT = ['node', 'import', 'browser', 'production'];
const SERVER = ['node', 'import', 'production'];

/** `typeof` of exports as the model gives it; the test files assume that the sides agree. */
function typesOf(/** @type {string[][]} */ exports, /** @type {string[][]} */ sides) {
	const [first, ...rest] = sides.map((conditions) => model({ conditions, types: exports, names: [] }).types);
	for (const r of rest) same('the types on the two sides', first, r);
	return exports.map(([s, x], i) => [s, x, first[i]]);
}

const listed = (/** @type {string} */ profile) => table.filter((r) => r[2] === profile).flatMap(([s, names]) => names.map((x) => [s, x]));
const others = model({ modules: true }).flatMap((/** @type {any[]} */ [s, xs]) => xs.map((/** @type {string[]} */ [x]) => [s, x]));

const HEAD = `Generated by ${SCRIPT}. Do not edit: regenerate.`;
const importsOf = (/** @type {string[][]} */ types) => {
	const modules = [...new Set(types.map(([s]) => s))];
	return `${modules.map((s, i) => `import * as m${i} from '${s}';`).join('\n')}\n\nconst modules = { ${modules.map((s, i) => `'${s}': m${i}`).join(', ')} };`;
};
const lines = (/** @type {any[]} */ l) => `[\n${l.map((x) => `\t${JSON.stringify(x)}`).join(',\n')}\n]`;

const test = (/** @type {{ profile?: string, description: string, fields: string, before?: string }} */ c) => `// ${HEAD}
// The expected values come from the Lean model (formal/lean/SvelteStdlib/Pkg00Front10.lean, Annex D.10).
import { defineTest } from '#harness';
${c.before ?? ''}
export default defineTest({
	spec: ${JSON.stringify(['conformance.runtime.exports', ...(c.profile ? [`conformance.runtime.exports.${c.profile}`] : [])])},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: 'runtime',
${c.fields}
});
`;

/** @type {Map<string, string>} */
const files = new Map();

/** A module test: the namespaces are read in the client and in the server graph. */
function moduleTest(/** @type {string} */ name, /** @type {string | undefined} */ profile, /** @type {string[][]} */ exports, /** @type {string} */ description, { server = false, options = '', before = '' } = {}) {
	const types = typesOf(exports, server ? [SERVER] : [CLIENT, SERVER]);
	files.set(`${name}/main.svelte.js`, `// ${HEAD}\n${before}${importsOf(types)}\n\nexport const typeOf = (spec, name) => typeof modules[spec][name];\n`);
	files.set(
		`${name}/test.js`,
		test({
			profile,
			description,
			before: `
/** Module, export and its type. */
const types = ${lines(types)};

function check({ module, assert }) {
	for (const [spec, name, type] of types) assert.equal(module.typeOf(spec, name), type, \`\${name} of \${spec}\`);
}
`,
			fields: `${options}${server ? `\tmodes: ['server'],\n` : '\ttest: check,\n'}\ttestServer: check`
		})
	);
}

/** A component test, for the profiles that a module test does not belong to: the component shows the types. */
function componentTest(/** @type {string} */ profile, /** @type {string} */ description, /** @type {string} */ fields) {
	const types = typesOf(listed(profile), [CLIENT, SERVER]);
	const script = importsOf(types).split('\n').map((l) => (l ? `\t${l}` : l)).join('\n');
	const body = types.map(([s, x]) => `<p>${x}: {typeof modules['${s}'].${x}}</p>`).join('\n');
	files.set(`${profile}/main.svelte`, `<!-- ${HEAD} -->\n<script>\n${script}\n</script>\n\n${body}\n`);
	files.set(`${profile}/test.js`, test({ profile, description, before: `\nconst html = ${lines(types.map(([, x, t]) => `<p>${x}: ${t}</p>`))}.join('\\n');\n`, fields: `${fields}\thtml` }));
}

moduleTest('core', 'core', listed('core'), 'The 15 exports of svelte that belong to the core profile are functions in the client and in the server runtime');
moduleTest('core-modules', undefined, others, 'The exports of the other public modules of the core profile and their types, in the client and in the server runtime (in a process of its own, for the stub of matchMedia)', { options: '\tisolate: true,\n', before: "import './media.js';\n" });
// jsdom does not implement window.matchMedia, which svelte/motion and devicePixelRatio of
// svelte/reactivity/window call when they are evaluated.
files.set('core-modules/media.js', `// ${HEAD}\nwindow.matchMedia = (media) => Object.assign(new window.EventTarget(), { media, matches: false });\n`);
moduleTest('ssr', 'ssr', listed('ssr'), 'svelte/server exports the function render (server mode only: the module belongs to the ssr profile)', { server: true });
moduleTest('experimental-async', 'experimental-async', listed('experimental-async'), 'fork and hydratable of svelte are functions in the client and in the server runtime', { options: '\tcompileOptions: { experimental: { async: true } },\n' });
moduleTest('custom-renderers', 'custom-renderers', listed('custom-renderers'), 'svelte/renderer exports the function createRenderer in the client and in the server runtime', { options: '\tcompileOptions: { experimental: { customRenderer: true } },\n' });
componentTest('hydration', 'hydrate of svelte is a function in the server runtime (server mode) and in the client runtime (hydrate mode); there is no client mode, since the export belongs to the hydration profile', `\tmodes: ['server', 'hydrate'],\n\tcompileOptions: { runes: true },\n`);
componentTest('legacy', 'The exports of svelte that belong to the legacy profile and the 13 exports of svelte/legacy are functions in the client and in the server runtime (the component is in legacy mode)', '');

// ---- output -------------------------------------------------------------------------------------

const count = new Set([...files.keys()].map((f) => path.dirname(f))).size;
const existing = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
if (check) {
	const problems = existing.filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		if (!existing.includes(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${NAME}: ${count} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${NAME}: ${count} tests written`);
}
