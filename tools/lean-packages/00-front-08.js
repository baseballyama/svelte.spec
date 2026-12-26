#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-08) for the codes that the compiler
 * reports (conformance.diag.code-form, conformance.compiler.no-implementation-warnings), from the
 * unified check of the Lean static semantics (`svelte-model check-unified` and `check-module-unified`,
 * the functions that the theorems of formal/lean/SvelteStatic/Pkg00Front08.lean are about).
 *
 * - warnings-*: components and a module with occurrences of many different warnings. A test compares
 *   the whole multiset of the codes (at the reference level), so a code that is not in Annex C, or one
 *   written in another way, fails it;
 *   For warnings-styles, the model of styling (`svelte-model css-unused`, `reported`) says which selectors are
 *   reported with css_unused_selector: they are the argument `unused` of `componentWarnings`;
 * - quiet-*: a component and a module without a warning;
 * - error-*: one error of each source: the grammar, an early error, the compile options, a module.
 *
 * The script stops if a table of `svelte-model diagnostic-codes` differs from the table of Annex C
 * (the same codes in the same order), so that the theorems are about the codes of the document; if an
 * expected code is not in the tables; if the model gives the form of conformance.diag.code-form to other
 * strings than the regular expression of the requirement does; and if the warning tests together do not
 * expect every code of WARNINGS (each listed code is a different fault).
 *
 *   node tools/lean-packages/00-front-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { warningCodes } from '../lean-check/codes.js';
import { a11yCodes } from '../lean-check/a11y.js';
import { unifiedComponents, unifiedModules, run } from '../lean-check/unified-run.js';

const KEY = '00-front-08';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

const FORM = 'conformance.diag.code-form';
const NO_OTHER = 'conformance.compiler.no-implementation-warnings';

// ---- the tables of Annex C ---------------------------------------------------------------------
const annex = fs.readFileSync(path.join(ROOT, 'spec/92-annex-c-diagnostics/02-catalogue.md'), 'utf8').split('\n');
/** The first column of a table of Annex C.
 * @param {string} name */
const table = (name) => {
	const start = annex.findIndex((l) => l.startsWith('## ') && l.includes(`{#sec-diagnostics-catalogue-${name}}`));
	if (start < 0) throw new Error(`Annex C has no table ${name}`);
	const out = [];
	for (let i = start + 1; i < annex.length && !annex[i].startsWith('## '); i++) {
		const m = /^\| `([^`]*)` \|/.exec(annex[i]);
		if (m) out.push(m[1]);
	}
	return out;
};
const TABLES = {
	compileErrors: table('compile-errors'),
	compileWarnings: table('compile-warnings'),
	runtime: ['client-errors', 'client-warnings', 'server-errors', 'server-warnings', 'shared-errors', 'shared-warnings'].flatMap(table)
};
const documented = Object.values(TABLES).flat();
/** Strings that are nearly codes. */
const NEAR = ['', '_', 'a', 'z9_', '0a', 'A', 'aB', 'a-b', 'a b', 'a\n', 'é', 'aé', 'a.b', '`a', '{', 'a{', '@a', 'a/', 'a:'];
const model = run('diagnostic-codes', [...documented, ...NEAR]);
for (const [name, codes] of Object.entries(TABLES)) {
	if (JSON.stringify(model[name]) !== JSON.stringify(codes)) {
		const diff = [...codes.filter((c) => !model[name].includes(c)), ...model[name].filter((/** @type {string} */ c) => !codes.includes(c))];
		throw new Error(`the table ${name} of the model is not that of Annex C: ${diff.join(', ') || 'another order'}`);
	}
}
[...documented, ...NEAR].forEach((s, i) => {
	const [known, form] = model.answers[i];
	if (known !== documented.includes(s)) throw new Error(`${JSON.stringify(s)}: the model says that it is ${known ? '' : 'not '}a code`);
	if (form !== /^[a-z][a-z0-9_]*$/.test(s)) throw new Error(`${JSON.stringify(s)}: the form differs from the regular expression of ${FORM}`);
});

// ---- the cases -----------------------------------------------------------------------------------
/** @typedef {{ name: string, file: string, description: string, source: string, co: Record<string, any>, filename: string, expect: 'warnings' | 'quiet' | 'error', styles?: { before: string, content: string, template: any[] }, out?: any, syntax?: any, acornRejects?: boolean }} Case */
/** @type {Case[]} */
const cases = [];
/** @param {Case['expect']} expect @param {string} name @param {string} description @param {string} source @param {Record<string, any>} [co] @param {string} [file] */
const add = (expect, name, description, source, co = {}, file = 'main.svelte') => {
	const full = expect === 'warnings' ? `warnings-${name}` : `${expect}-${name}`;
	cases.push({ name: full, file, description, source, co, expect, filename: path.join(OUT, full, file) });
};

add(
	'warnings',
	'a11y',
	'a component with the accessibility warnings',
	`<script>
	let { f, x } = $props();
</script>

<a href="/" accesskey="a">a</a>
<div role="listbox" tabindex="0" aria-activedescendant="i"></div>
<div aria-activedescendant="i"></div>
<meta aria-hidden="true" />
<input type="text" autocomplete="nope" />
<meta role="button" />
<input autofocus />
<div onclick={f}></div>
<button></button>
<marquee>x</marquee>
<figure><p>x</p><figcaption>y</figcaption><p>z</p></figure>
<div><figcaption>y</figcaption></div>
<h1 aria-hidden="true">x</h1>
<img src="/a.png" alt="a photo of x" />
<div aria-label></div>
<div aria-hidden="maybe"></div>
<div aria-labelledby></div>
<div role="heading" aria-level="x"></div>
<div aria-live="x"></div>
<div aria-relevant="x"></div>
<div role="checkbox" aria-checked="x" tabindex="0"></div>
<div role="button" onclick={f} onkeydown={f}></div>
<a href="#">x</a>
<label>x</label>
<video src="/a.mp4"></video>
<div scope="col"></div>
<img src="/a.png" />
<h2></h2>
<div onmouseover={f}></div>
<div role="widget"></div>
<button role="article">x</button>
<li onclick={f} onkeydown={f}>x</li>
<h3 role="button" tabindex="0">x</h3>
<div tabindex="0">x</div>
<nav role="navigation">x</nav>
<button tabindex="1">x</button>
<div role="slider" tabindex="0"></div>
<div role="article" aria-checked="true"></div>
<a href="/" aria-checked="true">x</a>
<div aria-unknown="x"></div>
<div role="unknown"></div>
{x}
`
);

add(
	'warnings',
	'markup',
	'a component in runes mode with the warnings about elements, attributes, blocks, comments and scripts',
	`<script module foo="a">
	import Old from './Old.svelte';

	export function make(target) {
		new Old({ target });
	}
</script>

<script>
	import lower from './Old.svelte';

	let { C, x } = $props();
	let count = $state(0);
	let plain = 1;
	const copy = count;

	function inner() {
		class A {}
		return new (class {})() && A;
	}

	function change() {
		plain = 2;
		count = 1;
		inner();
	}
</script>

<div is="x-y">a</div>
<button {onclick}>a</button>
<div a:b="c">a</div>
<div className="a">a</div>
<C a="{x}" />
<p>a&#x202a;b</p>
{#if x} {/if}
<div />
<lower></lower>
<button onclick={change}>a</button>
<svelte:component this={C} />
<svelte:element this="b">a</svelte:element>
{#if x}<svelte:self />{/if}
<slot></slot>
<!-- svelte-ignore foo_bar -->
<b>a</b>
<!-- svelte-ignore a11y-autofocus -->
<b>a</b>
<p>{plain} {copy}</p>
<form>{#if x}<form>a</form>{/if}</form>
<ul><li>a<li>b</li></ul>
`
);

add(
	'warnings',
	'legacy',
	'a component in legacy mode with the warnings about props, reactive statements, stores and bindings',
	`<script context="module">
	let shared = 0;

	export function set(v) {
		shared = v;
	}
</script>

<script>
	import { state } from './store.js';

	export let unused;
	let list = [[1, 2]];
	let sum = $state(0);
	let total;

	$: total = shared + 1;

	function f() {
		$: list;
	}
</script>

{#each list as [first, ...others]}
	<input bind:value={others[0]} />{first}
{/each}
<button on:click={f}>{sum} {total}</button>
`
);

add(
	'warnings',
	'options',
	'a component with the warnings about its options and an on: directive',
	`<svelte:options customElement="x-y" accessors immutable />

<script context="module">
	export const a = 1;
</script>

<script>
	let props = $props();
</script>

<button on:click={() => props.a}>a</button>
`
);

add(
	'warnings',
	'module',
	'a Svelte module with warnings',
	`import Old from './Old.svelte';

let count = $state(0);
export const copy = { count };

export function make(target) {
	class A {}
	count += 1;
	new Old({ target });
	return new (class {})() && A;
}
`,
	{},
	'main.svelte.js'
);

add(
	'warnings',
	'compile-options',
	'a component whose compile options are removed options',
	'<p>a</p>\n',
	{ enableSourcemap: true, hydratable: true, loopGuardTimeout: 100 }
);

{
	const before = '<h2></h2>\n<p>a</p>\n\n';
	const content = '\n\tp {\n\t\tcolor: red;\n\t}\n\n\t.a {\n\t\tcolor: red;\n\t}\n\n\th2 p, h2 {\n\t\tcolor: red;\n\t}\n';
	add('warnings', 'styles', 'a component with two unused selectors and an empty heading', `${before}<style>${content}</style>\n`);
	const el = (/** @type {number} */ id, /** @type {string} */ tag, /** @type {any[]} */ kids) => ({ el: { id, tag, attrs: [], kids } });
	cases[cases.length - 1].styles = { before, content, template: [el(0, 'h2', []), el(1, 'p', ['text'])] };
}

add('quiet', 'component', 'a component without a condition of a warning', `<script>\n\tlet { a } = $props();\n\tlet n = $state(0);\n</script>\n\n<button onclick={() => n++}>{a} {n}</button>\n\n<style>\n\tbutton {\n\t\tcolor: red;\n\t}\n</style>\n`);
add('quiet', 'module', 'a Svelte module without a condition of a warning', 'let n = $state(0);\n\nexport function up() {\n\tn += 1;\n\treturn n;\n}\n', {}, 'main.svelte.js');

add('error', 'syntax', 'a component that the grammar does not match', '{#unless x}a{/unless}\n');
add('error', 'early', 'a component with an early error', '<script>\n\tconst a = 1;\n\ta = 2;\n</script>\n\n{a}\n');
add('error', 'options', 'a component whose compile options are invalid', '<p>a</p>\n', { nonsense: true });
add('error', 'module', 'a Svelte module with an early error', 'export let a = $derived(1);\n', {}, 'main.svelte.js');

/** The warnings that the warning tests expect together: every compile warning of Annex C except
 * - `options_renamed_ssr_dom`: the harness sets the option `generate` itself;
 * - `a11y_incorrect_aria_attribute_type_id`: no attribute has this type (sec-diagnostics-reserved). */
const LEFT_OUT = ['options_renamed_ssr_dom', 'a11y_incorrect_aria_attribute_type_id'];
const WARNINGS = TABLES.compileWarnings.filter((c) => !LEFT_OUT.includes(c));

// ---- the model -----------------------------------------------------------------------------------
const warnings = warningCodes(ROOT);
const a11y = a11yCodes(path.join(ROOT, 'formal/lean'));
await unifiedComponents(cases.filter((c) => c.file === 'main.svelte'), { warnings, a11y });
await unifiedModules(cases.filter((c) => c.file !== 'main.svelte'), { warnings });

// the selectors that the model of styling reports
for (const c of cases) {
	if (!c.styles) continue;
	const [r] = run('css-unused', [{ ...c.styles, literals: [], runes: false, outside: [] }]);
	if (r.syntaxError || r.errors.length || !r.distinct) throw new Error(`${c.name}: not a style sheet of the model`);
	c.out.diagnostics.push(...r.reported.map(() => ({ code: 'css_unused_selector', severity: 'warning' })));
}

/** @type {Map<string, string>} */
const files = new Map();
const seen = new Set();
for (const c of cases) {
	if (c.acornRejects || (!c.syntax && (!c.out || c.out.error))) throw new Error(`${c.name}: ${c.out?.error ?? 'no output of the model'}`);
	/** @type {{ code: string, severity: string }[]} */
	const ds = c.syntax ? [{ code: c.syntax.code, severity: 'error' }] : c.out.diagnostics;
	const errs = [...new Set(ds.filter((d) => d.severity === 'error').map((d) => d.code))];
	const warns = ds.filter((d) => d.severity === 'warning').map((d) => d.code).sort();
	for (const code of errs) if (!TABLES.compileErrors.includes(code)) throw new Error(`${c.name}: ${code} is no compile error of Annex C`);
	for (const code of warns) if (!TABLES.compileWarnings.includes(code)) throw new Error(`${c.name}: ${code} is no compile warning of Annex C`);
	if (c.expect === 'error' ? errs.length !== 1 : errs.length) throw new Error(`${c.name}: the errors are ${errs.join(', ') || 'none'}`);
	if (c.expect !== 'error' && (c.expect === 'quiet') !== (warns.length === 0)) throw new Error(`${c.name}: the warnings are ${warns.join(', ') || 'none'}`);
	if (c.expect === 'warnings') warns.forEach((w) => seen.add(w));
	const fields = [
		`spec: ${JSON.stringify(c.expect === 'error' ? [FORM] : [NO_OTHER, FORM])}`,
		`description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)}`,
		`kind: '${c.expect === 'error' ? 'compile-error' : c.expect === 'quiet' ? 'compile' : 'compile-warning'}'`
	];
	if (Object.keys(c.co).length) fields.push(`compileOptions: ${JSON.stringify(c.co)}`);
	if (c.expect === 'error') fields.push(`error: { code: ${JSON.stringify(errs[0])} }`);
	else fields.push("level: 'reference'", `warnings: ${JSON.stringify(warns)}`);
	files.set(`${c.name}/${c.file}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the static semantics\n` +
			'// (formal/lean/SvelteStatic/Pkg00Front08.lean, Annex D). Do not edit: regenerate.\n' +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n${fields.map((f) => `\t${f}`).join(',\n')}\n});\n`
	);
}
const missing = WARNINGS.filter((c) => !seen.has(c));
if (missing.length) throw new Error(`no warning test expects ${missing.join(', ')}`);

// ---- the files -----------------------------------------------------------------------------------
/** @param {string} dir @returns {string[]} */
const list = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? list(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const present = list(OUT).map((f) => path.relative(OUT, f).split(path.sep).join('/'));
const extra = present.filter((f) => !files.has(f));
if (check) {
	const bad = [...extra.map((f) => `${f}: extra`)];
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) bad.push(`${f}: missing`);
		else if (fs.readFileSync(p, 'utf8') !== text) bad.push(`${f}: different`);
	}
	if (bad.length) {
		console.error(bad.join('\n'));
		process.exit(1);
	}
} else {
	for (const f of extra) fs.rmSync(path.join(OUT, f));
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
}
console.log(`90-formal-pkg-${KEY}: ${cases.length} tests, ${seen.size} different warnings`);
