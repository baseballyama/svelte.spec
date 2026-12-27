#!/usr/bin/env node
/**
 * Work package 01-source-text-11: the options object of a compilation (sec-compile-options-errors,
 * sec-compile-options-warnings, sec-compile-options-combination).
 *
 * Runs `svelte-model pkg-01-source-text-11` (formal/lean/SvelteElements/Pkg01SourceText11Command.lean), whose
 * `compile` and `compileModule` the theorems of formal/lean/SvelteElements/Pkg01SourceText11Reqs.lean and
 * Pkg01SourceText11Combine.lean are about (Annex D), and writes tests/suite/90-formal-pkg-01-source-text-11. The model
 * decides whether each source text is accepted with its options, the code of the error, the warnings, the number of
 * calls of a function option, and the resolved options that the runtime tests observe.
 *
 *   node tools/lean-packages/01-source-text-11.js            write the tests
 *   node tools/lean-packages/01-source-text-11.js --check    compare them with the files (exit code 1 on a difference)
 *
 * SVELTE_MODEL_BIN selects another `svelte-model` executable.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput, optValue } from '../lean-check/codes.js';
import { extInput, moduleInput } from '../lean-check/es.js';
import { sideTable, moduleSideTable, declarations } from '../lean-check/unified.js';
import { rekey, run } from '../lean-check/unified-run.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-01-source-text-11';
const OUT = path.join(ROOT, 'tests/suite', KEY);

// ---- function options ------------------------------------------------------------------------------

/** A function option, with its form for the model and its JavaScript source. */
class Fn {
	/** @param {(filename: string) => any} model @param {string} source @param {boolean} once */
	constructor(model, source, once = false) {
		this.model = model;
		this.source = source;
		this.once = once;
	}
}
/**
 * A function that returns `result` for the argument `{ filename }` with the file name of the component, and `otherwise`
 * for every other argument. With `once`, a second call throws; with `never`, every call.
 * @param {any} result @param {any} otherwise @param {{ once?: boolean, never?: boolean }} [o]
 */
const when = (result, otherwise, { once = false, never = false } = {}) =>
	new Fn(
		(filename) => ({ filename: { is: filename, result: optValue(result, filename), otherwise: optValue(otherwise, filename) } }),
		`(options) => {\n${never ? `\tthrow new Error('called');\n` : ''}${once ? `\tif (++calls > 1) throw new Error('called twice');\n` : ''}\tconst ok = Object.keys(options).join() === 'filename' && /[\\\\/]main\\.svelte$/.test(options.filename);\n\treturn ok ? ${js(result)} : ${js(otherwise)};\n}`,
		once
	);
/** A `warningFilter` that returns the given value for each code of `list`, and `otherwise` for other codes. */
const byCode = (/** @type {Record<string, any>} */ list, /** @type {any} */ otherwise) =>
	new Fn(
		(filename) => ({ codes: { list: Object.entries(list).map(([code, r]) => ({ code, result: optValue(r, filename) })), otherwise: optValue(otherwise, filename) } }),
		`(warning) => {\n\tconst values = ${js(list)};\n\treturn warning.code in values ? values[warning.code] : ${js(otherwise)};\n}`
	);

/** The JavaScript source of a value. @returns {string} */
function js(/** @type {any} */ v) {
	if (v instanceof Fn) return v.source;
	if (Array.isArray(v)) return `[${v.map(js).join(', ')}]`;
	if (v && typeof v === 'object') return `{ ${Object.entries(v).map(([k, x]) => `${/^\w+$/.test(k) ? k : JSON.stringify(k)}: ${js(x)}`).join(', ')} }`;
	return v === undefined ? 'undefined' : JSON.stringify(v);
}
/** The value for the model. @returns {any} */
function model(/** @type {any} */ v, /** @type {string} */ filename) {
	if (v instanceof Fn) return v.model(filename);
	if (v && typeof v === 'object' && !Array.isArray(v)) return { object: Object.entries(v).map(([key, x]) => ({ key, value: model(x, filename) })) };
	return { value: optValue(v, filename) };
}

// ---- the cases -------------------------------------------------------------------------------------

/**
 * @typedef {{ name: string, spec: string[], options: any, source: string, module?: boolean, isolate?: boolean, calls?: Record<string, number>, unused?: string[], runtime?: boolean, description?: string }} Case
 */
/** @type {Case[]} */
const cases = [];
const req = (/** @type {string} */ r) => (r.includes('.') ? r : `options.compile.${r}`);
const P = '<p>x</p>\n';
const element = (/** @type {string} */ attributes) => `<svelte:options ${attributes} />\n\n${P}`;
/** @param {string | string[]} spec @param {string} name @param {any} options @param {Partial<Case>} [more] */
const add = (spec, name, options, more = {}) => cases.push({ name, spec: [spec].flat().map(req), options, source: P, ...more });
/** @param {string | string[]} spec @param {string} name @param {any} options @param {Partial<Case>} [more] */
const mod = (spec, name, options, more = {}) => add(spec, `module-${name}`, options, { module: true, source: 'export const a = 1;\n', ...more });

// options.compile.unrecognised: the name counts, not the value
add('unrecognised', 'unrecognised-top', { foo: undefined });
add('unrecognised', 'unrecognised-case', { Runes: true });
add('unrecognised', 'unrecognised-experimental', { experimental: { async: true, foo: undefined } });
add('unrecognised', 'unrecognised-compatibility', { compatibility: { componentApi: 4, async: true } });
mod('unrecognised', 'unrecognised-top', { foo: undefined });
mod('unrecognised', 'unrecognised-experimental', { experimental: { foo: undefined } });
// the component-only and the removed options are known in a module compilation, and not validated
mod(['unrecognised', 'removed', 'removed-warning'], 'component-only', { runes: 5, css: 'x', compatibility: { foo: 1 }, legacy: true, tag: 'x', hydratable: true, accessors: 'x' });

// options.compile.invalid-value: one value for each kind of option, near an accepted one
for (const [name, options] of /** @type {Array<[string, any]>} */ ([
	['boolean-zero', { preserveComments: 0 }],
	['boolean-string', { hmr: 'true' }],
	['boolean-function', { preserveWhitespace: when(true, true) }],
	['deprecated-null', { immutable: null }],
	['custom-element', { customElement: 'true' }],
	['namespace-uri', { namespace: 'http://www.w3.org/2000/svg' }],
	['namespace-with-attribute', { namespace: 'foreign' }],
	['fragments', { fragments: 'dom' }],
	['string-null', { name: null }],
	['string-output', { cssOutputFilename: 1 }],
	['function', { cssHash: 'x' }],
	['filter', { warningFilter: true }],
	['experimental-array', { experimental: [] }],
	['experimental-function', { experimental: when({}, {}) }],
	['compatibility-false', { compatibility: false }],
	['async', { experimental: { async: 1 } }],
	['component-api', { compatibility: { componentApi: '4' } }]
]))
	add('invalid-value', `invalid-${name}`, options, name === 'namespace-with-attribute' ? { source: element('namespace="svg"') } : {});
mod('invalid-value', 'invalid-experimental', { experimental: null });
mod('invalid-value', 'invalid-root-dir', { rootDir: false });
mod('invalid-value', 'invalid-filter', { warningFilter: 'x' });
// every option with an accepted value, and every option undefined
add(['invalid-value', 'css-value', 'custom-renderer-value'], 'accepted-all', {
	rootDir: '', warningFilter: byCode({}, true), runes: true, namespace: 'mathml', css: 'external', customElement: false,
	preserveComments: true, preserveWhitespace: true, fragments: 'tree', discloseVersion: false, compatibility: { componentApi: 4 }, hmr: false,
	name: 'X', cssHash: when('a', 'a'), cssOutputFilename: 'a.css', outputFilename: '', modernAst: true, sourcemap: null,
	experimental: { async: true, customRenderer: true }
});
add(['unrecognised', 'invalid-value', 'removed', 'removed-warning', 'deprecated-warning', 'css-value', 'custom-renderer-value'], 'undefined-all', Object.fromEntries(
	['rootDir', 'warningFilter', 'experimental', 'runes', 'namespace', 'css', 'customElement', 'preserveComments', 'preserveWhitespace', 'fragments', 'discloseVersion', 'compatibility', 'accessors', 'immutable', 'hmr', 'name', 'cssHash', 'cssOutputFilename', 'outputFilename', 'modernAst', 'sourcemap',
		'legacy', 'format', 'tag', 'sveltePath', 'errorMode', 'varsReport', 'loopGuardTimeout', 'enableSourcemap', 'hydratable'].map((k) => [k, undefined])
), { isolate: true });

// options.compile.custom-renderer-value
for (const [name, v] of /** @type {Array<[string, any]>} */ ([
	['false', false], ['null', null], ['number', 1], ['object', {}], ['dot', '.'], ['dots', '..'], ['relative', './r'], ['parent', '../r'], ['backslash', '.\\r'], ['parent-backslash', '..\\r'],
	['near-dot', '.r'], ['near-dots', '...'], ['near-inside', 'a/./r'], ['empty', '']
]))
	add('custom-renderer-value', `renderer-${name}`, { experimental: { customRenderer: v } });
mod('custom-renderer-value', 'renderer-relative', { experimental: { customRenderer: './r' } });
mod('custom-renderer-value', 'renderer-package', { experimental: { customRenderer: 'r' } });

// options.compile.removed: also for falsy values
[['legacy', null], ['format', 'esm'], ['tag', ''], ['sveltePath', 0], ['errorMode', 'throw'], ['varsReport', false]].forEach(([k, v]) =>
	add('removed', `removed-${String(k).toLowerCase()}`, { [/** @type {string} */ (k)]: v }));

// options.compile.css-value, css-unused, css-function
const injected = element('css="injected"');
for (const [name, v] of /** @type {Array<[string, any]>} */ ([['true', true], ['false', false], ['none', 'none'], ['inline', 'inline'], ['null', null]])) add('css-value', `css-${name}`, { css: v });
for (const [name, v] of /** @type {Array<[string, any]>} */ ([['true', true], ['none', 'none'], ['null', null]])) add('css-unused', `css-unused-${name}`, { css: v }, { source: injected });
add('css-unused', 'css-unused-function', { css: when('none', 'none') }, { source: injected });
add('css-unused', 'css-unused-not-called', { css: when('injected', 'injected', { never: true }) }, { source: injected, calls: { css: 0 } });
add('css-function', 'css-function-called', { css: when('none', 'injected') });
add('css-function', 'css-function-once', { css: when('external', 'none', { once: true }) }, { calls: { css: 1 } });
add('css-function', 'css-function-undefined', { css: when(undefined, 'external') });
add('css-function', 'css-function-accepted', { css: when('injected', 'none') });

// options.compile.custom-element-function. The warning about the attribute shows whether the result is used.
const tag = element('customElement="x-a"');
add('custom-element-function', 'ce-function-once', { customElement: when(true, false, { once: true }) }, { source: tag, calls: { customElement: 1 } });
add('custom-element-function', 'ce-function-false', { customElement: when(false, true, { once: true }) }, { source: tag, calls: { customElement: 1 } });
add('custom-element-function', 'ce-function-string', { customElement: when('yes', true) });
add('custom-element-function', 'ce-function-number-attribute', { customElement: when(1, true) }, { source: tag });
add('custom-element-function', 'ce-function-null-attribute', { customElement: when(undefined, true) }, { source: element('customElement={null}') });

// options.compile.custom-renderer-function. `{@html}` is rejected in a custom renderer component.
const html = "{@html 'a'}\n";
const cr = (/** @type {any} */ v) => ({ experimental: { customRenderer: v } });
add('custom-renderer-function', 'renderer-function-called', cr(when(undefined, null)));
add('custom-renderer-function', 'renderer-function-true', cr(when(true, null)));
add('custom-renderer-function', 'renderer-function-string', cr(when('./r', null)), { source: html });
add('custom-renderer-function', 'renderer-function-null', cr(when(null, 'r')), { source: html });
add('custom-renderer-function', 'renderer-function-once', cr(when('r', 1, { once: true })), { calls: { 'experimental.customRenderer': 1 } });
add('custom-renderer-function', 'renderer-function-attribute', cr(when(1, 1)), { source: element('customRenderer={null}') + html });
add('custom-renderer-function', 'renderer-function-not-called', cr(when('r', 'r', { never: true })), { source: element('customRenderer={null}') + html, calls: { 'experimental.customRenderer': 0 } });
add('custom-renderer-function', 'renderer-function-not-called-module', cr(when(null, null, { never: true })), { source: element('customRenderer="r"') + html, calls: { 'experimental.customRenderer': 0 } });

// options.compile.removed-warning, deprecated-warning. The reference emits them once in a process: `isolate`.
const all = { loopGuardTimeout: 0, enableSourcemap: false, hydratable: null };
add(['removed-warning', 'deprecated-warning'], 'option-warnings-runes', { ...all, accessors: false, immutable: true, runes: true }, { isolate: true });
add(['removed-warning', 'deprecated-warning'], 'option-warnings-legacy', { hydratable: true, accessors: true, immutable: false, runes: false }, { isolate: true, source: element('accessors={false} immutable') });
add('deprecated-warning', 'option-warnings-single', { immutable: true, runes: true }, { isolate: true });

// options.compile.warning-filter: warnings of the options, a script, the template, an element of the options and a style sheet
const many = `<svelte:options accessors customElement="x-a" />

<script>
	let { a, b } = $props();
	const first = a;
	let plain = 0;
	const f = () => (plain += 1);
</script>

<img src="x" />
<div is="x"></div>
<button onclick={f}>{plain}{first}{b}</button>
<input autofocus />

<style>
	.unused {
		color: red;
	}
</style>
`;
/** The selectors that the analysis of the style sheet reports (the answer of SvelteStyle for this style sheet). */
const unused = ['.unused'];
const manyOptions = { runes: true, enableSourcemap: true, immutable: true };
const codes = ['options_removed_enable_sourcemap', 'options_deprecated_immutable', 'options_deprecated_accessors', 'options_missing_custom_element', 'state_referenced_locally', 'non_reactive_update', 'a11y_missing_attribute', 'attribute_avoid_is', 'a11y_autofocus', 'css_unused_selector'];
const falsy = [false, 0, '', null, undefined];
const half = (/** @type {number} */ n) => Object.fromEntries(codes.filter((_, k) => k % 2 === n).map((k, j) => [k, falsy[(j + n) % falsy.length]]));
add('warning-filter', 'filter-none', manyOptions, { source: many, unused, isolate: true });
add('warning-filter', 'filter-half', { ...manyOptions, warningFilter: byCode(half(0), 'yes') }, { source: many, unused, isolate: true });
add('warning-filter', 'filter-other-half', { ...manyOptions, warningFilter: byCode(half(1), 1) }, { source: many, unused, isolate: true });
add('warning-filter', 'filter-all', { ...manyOptions, warningFilter: byCode({}, undefined) }, { source: many, unused, isolate: true });
add('warning-filter', 'filter-error', { warningFilter: byCode({}, false), css: 'x' });
const manyModule = `let s = $state(0);
export const first = s;
export function f() {
	class Inner {}
	return new Inner();
}
export const g = () => new (class {})();
`;
mod('warning-filter', 'filter-none', { warningFilter: byCode({}, []) }, { source: manyModule });
mod('warning-filter', 'filter-one', { warningFilter: byCode({ state_referenced_locally: null }, true) }, { source: manyModule });
mod('warning-filter', 'filter-others', { warningFilter: byCode({ state_referenced_locally: {} }, 0) }, { source: manyModule });

add('warning-filter', 'filter-style', { ...manyOptions, warningFilter: byCode({ css_unused_selector: 0 }, true) }, { source: many, unused, isolate: true });
add('warning-filter', 'filter-not-style', { ...manyOptions, warningFilter: byCode({ css_unused_selector: 1 }, '') }, { source: many, unused, isolate: true });

// options.combine.element-wins: one component that shows the six options
const show = (/** @type {string} */ options) => `${options}<script>
	export let p = 1;
	let o = { n: 1 };
	function change() {
		o.n += 1;
		o = o;
	}
</script>

<svelte:element this="a" on:click={change}>  {o.n} b  </svelte:element>
<p>{p}</p>

<style>
	p {
		color: red;
	}
</style>
`;
const set = (/** @type {boolean} */ on, /** @type {string} */ ns) => ({ namespace: ns, css: on ? 'injected' : 'external', immutable: on, accessors: on, preserveWhitespace: on });
add('options.combine.element-wins', 'combine-element-on', { runes: true, ...set(false, 'html') }, { runtime: true, source: show('<svelte:options runes={false} namespace="svg" css="injected" immutable accessors preserveWhitespace />\n\n') });
add('options.combine.element-wins', 'combine-element-off', { runes: when(true, false), ...set(true, 'mathml') }, { runtime: true, source: show('<svelte:options runes={false} namespace="html" immutable={false} accessors={false} preserveWhitespace={false} />\n\n') });
add('options.combine.element-wins', 'combine-option-on', { runes: false, ...set(true, 'svg') }, { runtime: true, source: show('') });
add('options.combine.element-wins', 'combine-option-off', set(false, 'html'), { runtime: true, source: show('') });
// `export let` is an error in runes mode
add('options.combine.element-wins', 'combine-runes', { runes: false }, { source: '<svelte:options runes />\n\n<script>\n\texport let p;\n</script>\n\n<p>{p}</p>\n' });

// ---- the model -------------------------------------------------------------------------------------
const file = (/** @type {Case} */ c) => (c.module ? 'main.svelte.js' : 'main.svelte');
const options = (/** @type {Case} */ c) => ({ object: model({ ...c.options, filename: file(c), generate: 'client', dev: false }, file(c)) });
/** The span of the first occurrence of `text` (the source texts of the cases are ASCII). */
const span = (/** @type {string} */ source, /** @type {string} */ text) => ({ start: source.indexOf(text), stop: source.indexOf(text) + text.length });
const comps = cases.filter((c) => !c.module);
const convs = comps.map((c) => convert(c.source, {}));
const items = comps.map((c, k) => {
	const it = astItem(c.source, { fragments: convs[k].syntax.fragments });
	return { ...it, declarations: declarations(c.source, it) };
});
const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
/** @type {Map<Case, any>} */
const inputs = new Map();
comps.forEach((c, k) => {
	if (!asts[k].ok) throw new Error(`${c.name}: the model does not parse the source text: ${JSON.stringify(asts[k])}`);
	const component = asts[k].component;
	const input = codesInput({ ...convs[k], component, ...rekey(component, convs[k].syntax, convs[k].static) }, c.source, {}, { filename: file(c), warnings: [] });
	inputs.set(c, { ...input, es: extInput(input, c.source).es, side: sideTable(c.source), unusedSelectors: (c.unused ?? []).map((s) => span(c.source, s)), ...options(c) });
});
for (const c of cases.filter((c) => c.module)) inputs.set(c, { ...(await moduleInput(c.source)), side: await moduleSideTable(c.source), ...options(c) });
const outs = run('pkg-01-source-text-11', cases.map((c) => inputs.get(c)));

// ---- the tests ------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
/** @type {string[]} */
const table = [];
const q = (/** @type {any} */ v) => JSON.stringify(v);
const indent = (/** @type {string} */ s) => s.replace(/\n/g, '\n\t');
/**
 * The runtime test of the component `show`, from the resolved options. The harness puts external CSS into the document of
 * the client itself, so that only the server test shows that the styles are not injected.
 */
function observe(/** @type {any} */ e) {
	const ns = { html: 'http://www.w3.org/1999/xhtml', svg: 'http://www.w3.org/2000/svg', mathml: 'http://www.w3.org/1998/Math/MathML' }[/** @type {'html'} */ (e.namespace)];
	const text = (/** @type {number} */ n) => (e.preserveWhitespace ? `  ${n} b  ` : `${n} b`);
	const styles = e.css === 'injected';
	return `	modes: ['client', 'server'],
	test({ target, instance, flushSync, assert, window, document }) {
		const a = target.querySelector('a');
		assert.equal(a.namespaceURI, ${q(ns)}, 'namespace');
		assert.equal(a.textContent, ${q(text(1))}, 'preserveWhitespace');
${styles ? `		assert.ok([...document.querySelectorAll('style')].some((s) => s.textContent.includes('color')), 'css');\n` : ''}		assert.equal('p' in instance, ${e.accessors}, 'accessors');
		a.dispatchEvent(new window.MouseEvent('click', { bubbles: true }));
		flushSync();
		// the same object is assigned: the text changes unless the component is immutable
		assert.equal(a.textContent, ${q(text(e.immutable ? 1 : 2))}, 'immutable');
	},
	testServer({ head, assert }) {
		assert.equal(/<style[^>]*>[^<]*color/.test(head), ${styles}, 'css');
	}`;
}
cases.forEach((c, k) => {
	const r = outs[k];
	if (!r.diagnostics) throw new Error(`${c.name}: ${r.error}`);
	const of = (/** @type {string} */ s) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === s).map((/** @type {any} */ d) => d.code);
	const errors = of('error');
	const warnings = (r.warnings ?? of('warning')).sort();
	if (errors.length > 1) throw new Error(`${c.name}: more than one error: ${errors}`);
	for (const [name, n] of Object.entries(c.calls ?? {})) {
		const got = r.calls.filter((/** @type {any} */ x) => x.option === name).length;
		if (got !== n) throw new Error(`${c.name}: ${got} calls of ${name}`);
	}
	const src = js(c.options);
	const lines = [`\tspec: ${q(c.spec)}`];
	if (c.isolate) lines.push('\tisolate: true');
	const opts = `\tcompileOptions: ${indent(src)}`;
	if (c.runtime) {
		if (errors.length || !r.effective) throw new Error(`${c.name}: ${errors}`);
		lines.push(`\tkind: 'runtime'`, opts, observe(r.effective));
	} else if (errors.length) lines.push(`\tkind: 'compile-error'`, opts, `\terror: { code: ${q(errors[0])} }`);
	else lines.push(`\tkind: '${warnings.length ? 'compile-warning' : 'compile'}'`, opts, `\twarnings: ${q(warnings)}`);
	table.push(`${c.name}: ${errors[0] ?? 'accepted'} ${warnings}`);
	files.set(`${c.name}/${file(c)}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/01-source-text-11.js from the Lean model of the compile options\n` +
			`// (formal/lean/SvelteElements/Pkg01SourceText11.lean, Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n${src.includes('++calls') ? 'let calls = 0;\n\n' : ''}export default defineTest({\n${lines.join(',\n')}\n});\n`
	);
});
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');

// ---- the files ------------------------------------------------------------------------------------
if (process.argv.includes('--check')) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, content);
	}
	console.log(table.join('\n'));
}
