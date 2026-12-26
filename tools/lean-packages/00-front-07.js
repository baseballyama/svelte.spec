#!/usr/bin/env node
/**
 * Work package 00-front-07: the profiles of an implementation (sec-conformance-profiles).
 *
 * Runs `svelte-model pkg-00-front-07` (formal/lean/SvelteElements/Pkg00Front07Command.lean, Annex D)
 * and writes tests/suite/90-formal-pkg-00-front-07. The model decides whether each source text is
 * accepted, the code of the error, the warnings and, for the `run-*` cases, what the DOM shows after
 * `mount` and after each click.
 *
 *   node tools/lean-packages/00-front-07.js            write the tests
 *   node tools/lean-packages/00-front-07.js --check    compare them with the files (exit code 1 on a difference)
 *
 * SVELTE_MODEL_BIN selects another `svelte-model` executable.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput, optValue } from '../lean-check/codes.js';
import { rendererOption } from '../lean-check/a11y.js';
import { extInput, moduleInput } from '../lean-check/es.js';
import { sideTable, moduleSideTable, declarations } from '../lean-check/unified.js';
import { rekey, run } from '../lean-check/unified-run.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-00-front-07';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const FILENAME = 'main.svelte';
const P = 'conformance.profile.';

/**
 * @typedef {{ name: string, spec: string[], what: string, source: string, options: any, module?: boolean, clicks?: number[] }} Case
 */
/** @type {Case[]} */
const cases = [];

/** @param {string} body @param {string} template */
const script = (body, template) => `<script>\n${body.replace(/^/gm, '\t')}\n</script>\n\n${template}\n`;

// ---- async-* -----------------------------------------------------------------------------------
{
	const p = 'const p = Promise.resolve(1);\n';
	/** @type {Array<[string, string, string, boolean?]>} */
	const forms = [
		['template', script(p.trim(), '<p>{await p}</p>'), 'await in an expression tag'],
		['attribute', script(p.trim(), '{#if p}<p title={await p}>x</p>{/if}'), 'await in an attribute in an if block'],
		['derived', script(`${p}const x = $derived(await p);`, '<p>{x}</p>'), 'await in $derived'],
		['top-level', script(`${p}const x = await p;`, '<p>{x}</p>'), 'await at the top level of the instance script'],
		['module', `${p}const x = $derived(await p);\nexport const get = () => x;\n`, 'await in $derived in a Svelte module', true]
	];
	for (const [key, source, what, module] of forms)
		for (const on of [false, true])
			cases.push({
				name: `async-${key}--${on ? 'on' : 'off'}`,
				spec: [P + 'experimental-async' + (on ? '' : '.gated')],
				what: `${what} ${on ? 'with' : 'without'} experimental.async`,
				source,
				options: on ? { experimental: { async: true } } : {},
				module
			});
	// the option does not make every position valid, and it needs runes mode
	cases.push({
		name: 'async-directive--on',
		spec: [P + 'experimental-async'],
		what: 'await in the parameter of a use: directive with experimental.async',
		source: script(`${p}const act = () => {};`, '<p use:act={await p}>x</p>'),
		options: { experimental: { async: true } }
	});
	for (const on of [false, true])
		cases.push({
			name: `async-legacy--${on ? 'on' : 'off'}`,
			spec: [P + 'experimental-async' + (on ? '' : '.gated')],
			what: `await in an expression tag with the runes option false, ${on ? 'with' : 'without'} experimental.async`,
			source: forms[0][1],
			options: on ? { runes: false, experimental: { async: true } } : { runes: false }
		});
}

// ---- renderer-* --------------------------------------------------------------------------------
{
	/** @type {Array<[string, string]>} */
	const values = [
		['string', 'customRenderer="./renderer.js"'],
		['null', 'customRenderer={null}']
	];
	/** @type {Array<[string, any, string]>} */
	const configs = [
		['unset', {}, 'without experimental.customRenderer'],
		['empty', { experimental: { async: true } }, 'with another experimental option'],
		['true', { experimental: { customRenderer: true } }, 'with experimental.customRenderer true'],
		['name', { experimental: { customRenderer: 'pkg/renderer' } }, 'with the name of a module for experimental.customRenderer']
	];
	for (const [v, attribute] of values)
		for (const [o, options, what] of configs) {
			if (v === 'null' && o !== 'unset' && o !== 'name') continue;
			const on = o === 'true' || o === 'name';
			cases.push({
				name: `renderer-${v}--${o}`,
				spec: [P + 'custom-renderers' + (on ? '' : '.gated')],
				what: `${attribute.split('=')[0]} (${v}) in svelte:options ${what}`,
				source: `<svelte:options ${attribute} />\n\n<box>x</box>\n`,
				options
			});
		}
}

// ---- element-* ---------------------------------------------------------------------------------
{
	/** @type {Array<[string, string, string, any?]>} */
	const values = [
		['tag', 'customElement="x-a"', 'a valid tag name'],
		['object', "customElement={{ tag: 'x-a', shadow: 'open', props: { n: { type: 'Number', reflect: true } } }}", 'a valid object'],
		['null', 'customElement={null}', 'null'],
		['no-hyphen', 'customElement="xa"', 'a tag name without a hyphen'],
		['reserved', 'customElement="font-face"', 'a reserved tag name'],
		['number', 'customElement={42}', 'a number'],
		['props', "customElement={{ tag: 'x-a', props: { n: 'Number' } }}", 'props that are not an object of objects'],
		['shadow', "customElement={{ tag: 'x-a', shadow: 'closed' }}", 'another value of shadow'],
		['shadow-object', "customElement={{ tag: 'x-a', shadow: { mode: 'closed' } }}", 'an object for shadow'],
		['no-tag', "customElement={{ shadow: 'none' }}", 'an object without a tag'],
		['object-tag', "customElement={{ tag: 'xa' }}", 'an object with an invalid tag name'],
		['prop-type', "customElement={{ tag: 'x-a', props: { n: { type: 'Date' } } }}", 'an unknown type of a prop'],
		['prop-key', "customElement={{ tag: 'x-a', props: { n: { kind: 'String' } } }}", 'an unknown option of a prop'],
		['quoted-key', "customElement={{ 'tag': 'x-a' }}", 'an object with a quoted key'],
		['uppercase', 'customElement="X-a"', 'a tag name with an upper-case letter'],
		['no-value', 'customElement', 'no value'],
		['mixed', 'customElement="x-{1}"', 'text with an expression']
	];
	for (const [key, attribute, what] of values)
		for (const on of [false, true])
			cases.push({
				name: `element-${key}--${on ? 'on' : 'off'}`,
				spec: [P + 'custom-elements' + (on ? '' : '.gated')],
				what: `customElement with ${what} ${on ? 'and the compile option' : 'without the compile option'}`,
				source: `<svelte:options ${attribute} />\n\n<p>x</p>\n`,
				options: on ? { customElement: true } : {}
			});
}

// ---- mode-*: a statement that only one of the modes allows shows which mode was selected --------
{
	const spec = [P + 'legacy'];
	const legacy = 'export let n = 1;';
	const async = { experimental: { async: true } };
	/** @type {Array<[string, string, any, string]>} */
	const forms = [
		['await-template', script(legacy, '<p>{await n}</p>'), async, 'export let with a top-level await in the template'],
		['await-instance', script(`${legacy}\nawait n;`, '<p>{n}</p>'), async, 'export let with a top-level await in the instance script'],
		['await-function', script(`${legacy}\nconst f = async () => await n;`, '<button onclick={async () => await f()}>{n}</button>'), async, 'export let with await only in functions'],
		['rune', script(`${legacy}\nlet s = $state(1);`, '<p>{n}{s}</p>'), {}, 'export let with a free rune reference'],
		['rune-name', script(`import { writable } from 'svelte/store';\nconst state = writable(0);\n${legacy}`, '<p>{n}{$state}</p>'), {}, 'export let with a reference $state to a store'],
		['option-false-rune', script('let s = $state(1);', '<p>{s}</p>'), { runes: false }, 'a rune with the runes option false']
	];
	for (const [name, source, options, what] of forms) cases.push({ name: `mode-${name}`, spec, what, source, options });
}

// ---- run-* -------------------------------------------------------------------------------------
{
	const spec = [P + 'legacy'];
	const body = script("let a = 1;\nlet b = 'x';", '<button onclick={() => (a = a + 1)}>x</button>\n<button onclick={() => { b += a; a = 5; }}>y</button>\n<p>{a}</p>\n<div><p>{b + a}</p></div>\n<p>{b}</p>');
	/** @type {Array<[string, string, any, string]>} */
	const modes = [
		['neither', '', {}, 'no runes option'],
		['option-false', '', { runes: false }, 'the runes option false'],
		['option-true', '', { runes: true }, 'the runes option true'],
		['element-false', '<svelte:options runes={false} />\n\n', { runes: true }, 'runes={false} in svelte:options and the runes option true'],
		['element-true', '<svelte:options runes={true} />\n\n', { runes: false }, 'runes={true} in svelte:options and the runes option false']
	];
	for (const [key, prefix, options, what] of modes)
		cases.push({ name: `run-${key}`, spec, what: `Assignments to let variables with ${what}`, source: prefix + body, options, clicks: [0, 1, 0] });
	cases.push({
		name: 'run-reactive',
		spec,
		what: 'export let, reactive statements that depend on each other, and an on: directive',
		source: script('export let n = 1;\nlet a = 2;\n$: twice = sum + sum;\n$: sum = a + n;', '<button on:click={() => { a = 10; n += 1; }}>x</button>\n<button on:click={() => (n = 0)}>y</button>\n<p>{sum}</p>\n<p>{twice + a}</p>'),
		options: {},
		clicks: [0, 1, 1]
	});
	cases.push({
		name: 'run-reactive-forced',
		spec,
		what: 'A reactive statement that a handler overrides until its dependency changes, with the runes option false',
		source: script("let a = 1;\nlet b;\n$: b = a + 1;", '<button on:click={() => (b = 40)}>x</button>\n<button on:click={() => (a = 7)}>y</button>\n<p>{a}</p>\n<p>{b}</p>'),
		options: { runes: false },
		clicks: [0, 1, 0]
	});
}

// ---- the model ---------------------------------------------------------------------------------
/**
 * The answers of the JavaScript oracles. The reference parser rejects an invalid value of `customElement`;
 * the options element is then described by `codesInput` alone, from the syntax tree of the model.
 * @param {Case} c
 */
function facts(c) {
	try {
		return convert(c.source, c.options);
	} catch (e) {
		if (!c.name.startsWith('element-')) throw e;
		return { syntax: { externals: [], fragments: [] }, static: { bound: [], sites: [] }, options: { runes: null, customElement: false, experimentalAsync: false } };
	}
}
const convs = cases.map((c) => (c.module ? null : facts(c)));
const items = cases.flatMap((c, k) => {
	if (c.module) return [];
	const it = astItem(c.source, { fragments: convs[k].syntax.fragments });
	return [{ ...it, declarations: declarations(c.source, it) }];
});
const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
let next = 0;
const inputs = [];
for (const [k, c] of cases.entries()) {
	if (c.module) {
		// the options that the harness passes to compileModule (tests/harness/compile.js)
		const co = { filename: 'main.svelte.js', generate: 'client', dev: false, ...c.options };
		inputs.push({ ...(await moduleInput(c.source)), side: await moduleSideTable(c.source), compileOptions: optValue(co, co.filename), filtered: [] });
		continue;
	}
	const ast = asts[next++];
	if (!ast.ok) throw new Error(`${c.name}: the model does not parse the source text: ${JSON.stringify(ast)}`);
	const component = ast.component;
	const sheets = component.styles.map((/** @type {any} */ s) => s.sheet);
	const input = codesInput({ ...convs[k], component, ...rekey(component, convs[k].syntax, convs[k].static) }, c.source, c.options, { filename: FILENAME, warnings: [] });
	input.component.styles.forEach((/** @type {any} */ s, /** @type {number} */ i) => (s.sheet = sheets[i]));
	inputs.push({ ...input, es: c.name.startsWith('element-') ? [] : extInput(input, c.source).es, renderer: rendererOption(c.options), side: sideTable(c.source), clicks: c.clicks ?? [] });
}
const outs = run('pkg-00-front-07', inputs);

// ---- the tests ---------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
/** @type {string[]} */
const table = [];
const q = (/** @type {any} */ v) => JSON.stringify(v);
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	if (!c.module && !r.ready) throw new Error(`${c.name}: the inputs of mode determination do not fit together`);
	const codes = (/** @type {string} */ s) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === s).map((/** @type {any} */ d) => d.code);
	const errors = [...new Set(codes('error'))];
	const warnings = codes('warning').sort();
	if (errors.length > 1) throw new Error(`${c.name}: more than one error: ${errors}`);
	if (r.accepted !== !errors.length) throw new Error(`${c.name}: accepted ${r.accepted} with ${errors}`);
	const lines = [`\tspec: ${q(c.spec)}`, `\tdescription: ${q(`${c.what}${r.mode ? ` (${r.mode} mode)` : ''}`)}`];
	const opts = Object.keys(c.options).length ? [`\tcompileOptions: ${q(c.options)}`] : [];
	if (c.clicks) {
		if (!r.run) throw new Error(`${c.name}: the model does not run the component`);
		const [first, ...rest] = r.run;
		lines.push(`\tkind: 'runtime'`, ...opts);
		const steps = rest.map((/** @type {any} */ v, /** @type {number} */ i) => `\t\tclick(${c.clicks?.[i]});\n\t\tassert.deepEqual(shown(), ${q(v)});\n`).join('');
		lines.push(
			`\ttest({ target, assert, flushSync }) {\n` +
				`\t\tconst shown = () => [...target.querySelectorAll('p')].map((p) => p.textContent);\n` +
				`\t\tconst click = (k) => {\n\t\t\ttarget.querySelectorAll('button')[k].click();\n\t\t\tflushSync();\n\t\t};\n` +
				`\t\tassert.deepEqual(shown(), ${q(first)});\n${steps}\t}`
		);
	} else if (errors.length) lines.push(`\tkind: 'compile-error'`, ...opts, `\terror: { code: ${q(errors[0])} }`);
	else lines.push(`\tkind: '${warnings.length ? 'compile-warning' : 'compile'}'`, ...opts, `\twarnings: ${q(warnings)}`);
	table.push(`${c.name}: ${r.mode ?? 'module'} ${errors[0] ?? (c.clicks ? q(r.run) : 'accepted')} ${warnings}`);
	files.set(`${c.name}/${c.module ? 'main.svelte.js' : FILENAME}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/00-front-07.js from the Lean model of the profiles\n` +
			`// (formal/lean/SvelteElements/Pkg00Front07.lean, Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n${lines.join(',\n')}\n});\n`
	);
});
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');

// ---- the files ---------------------------------------------------------------------------------
if (process.argv.includes('--check')) {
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
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(table.join('\n'));
}
