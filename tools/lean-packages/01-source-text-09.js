#!/usr/bin/env node
/**
 * Work package 01-source-text-09: the attributes, the placement and the warnings of
 * `<svelte:options>` (sec-svelte-options).
 *
 * Runs `svelte-model pkg-01-source-text-09` (formal/lean/SvelteElements/Pkg01SourceText09Command.lean,
 * Annex D) and writes tests/suite/90-formal-pkg-01-source-text-09. The model decides whether each source
 * text is accepted, the code of the error, and the warnings.
 *
 *   node tools/lean-packages/01-source-text-09.js            write the tests
 *   node tools/lean-packages/01-source-text-09.js --check    compare them with the files (exit code 1 on a difference)
 *
 * SVELTE_MODEL_BIN selects another `svelte-model` executable.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput } from '../lean-check/codes.js';
import { rendererOption } from '../lean-check/a11y.js';
import { extInput } from '../lean-check/es.js';
import { sideTable, declarations } from '../lean-check/unified.js';
import { rekey, run } from '../lean-check/unified-run.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-01-source-text-09';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const FILENAME = 'main.svelte';
const E = 'options.element.';

/**
 * `reference`: the test is about the order of the checks, which only the reference level fixes. `options`
 * may hold functions; `optionsText` is then their source text in the test.
 * @typedef {{ name: string, spec: string, what: string, source: string, options: any, optionsText?: string, reference?: boolean }} Case
 */
/** @type {Case[]} */
const cases = [];
const P = '\n\n<p>x</p>\n';

/** @param {string} name @param {string} spec @param {string} what @param {string} source @param {any} [options] @param {Partial<Case>} [more] */
const add = (name, spec, what, source, options = {}, more = {}) =>
	cases.push({ name, spec: E + spec, what, source, options, ...more });
/** One case for each start tag of a self-closing `<svelte:options>`. @param {string} prefix @param {string} spec @param {Array<[string, string]>} tags @param {any} [options] */
const tags = (prefix, spec, list, options) => {
	for (const [name, tag] of list) add(`${prefix}-${name}`, spec, `<svelte:options ${tag} />`, `<svelte:options ${tag} />${P}`, options);
};

// ---- the element: duplicate, placement, content --------------------------------------------------
add('duplicate-top', 'duplicate', 'Two svelte:options at the top level', '<svelte:options runes />\n<p>x</p>\n<svelte:options />\n');
add('duplicate-nested', 'duplicate', 'A second svelte:options in an element', '<svelte:options />\n<p><svelte:options /></p>\n');
/** @type {Array<[string, string, string]>} */
const places = [
	['element', 'an element', '<div><svelte:options /></div>'],
	['each', 'the fallback of an each block', '{#each [] as x}{x}{:else}<p>a</p><svelte:options runes />{/each}'],
	['head', 'svelte:head', '<svelte:head><svelte:options /></svelte:head>'],
	['snippet', 'a snippet block', '{#snippet s()}<svelte:options />{/snippet}'],
	['component', 'a component', "<script>\n\timport A from './A.svelte';\n</script>\n\n<A><svelte:options /></A>"]
];
for (const [name, what, source] of places) add(`placement-${name}`, 'placement', `svelte:options in ${what}`, source + '\n');
/** @type {Array<[string, string, string]>} */
const contents = [
	['empty', 'no content', ''],
	['space', 'one space', ' '],
	['newline', 'a line feed', '\n'],
	['comment', 'a comment', '<!-- c -->'],
	['element', 'an element', '<p>x</p>'],
	['tag', 'an expression tag', '{1}']
];
for (const [name, what, content] of contents)
	add(`content-${name}`, 'content', `svelte:options with ${what}`, `<svelte:options runes>${content}</svelte:options>${P}`);

// ---- the kind and the name of an attribute ---------------------------------------------------------
tags('kind', 'attribute-kind', [
	['on', 'on:click={f}'],
	['bind', 'bind:runes'],
	['use', 'use:runes'],
	['style', 'runes style:color="red"'],
	['class', 'runes class:a'],
	['transition', 'transition:a'],
	['animate', 'animate:a'],
	['let', 'let:a'],
	['spread', '{...{ runes: true }}'],
	['attach', '{@attach f}']
]);
tags('unknown', 'unknown-attribute', [
	['foo', 'foo'],
	['case', 'Runes'],
	['compile-option', 'generate="client"'],
	['event', 'runes onclick={f}']
]);
tags('tag', 'tag', [
	['text', 'tag="x-a"'],
	['null', 'tag={null}'],
	['none', 'tag']
]);

// ---- the values ------------------------------------------------------------------------------------
tags('boolean', 'boolean', [
	['accepted', 'runes={false} immutable accessors="{true}" preserveWhitespace={true}'],
	['text', 'runes="true"'],
	['empty', 'preserveWhitespace=""'],
	['identifier', 'runes={yes}'],
	['parentheses', 'runes={((true))}'],
	['parentheses-string', "runes={('true')}"],
	['shorthand', '{accessors}'],
	['number', 'immutable={1}'],
	['null', 'accessors={null}'],
	['string', "preserveWhitespace={'false'}"],
	['two', 'immutable="{true}{false}"'],
	['operator', 'accessors={!false}']
]);
tags('namespace', 'namespace-value', [
	['html', 'namespace="html"'],
	['svg', "namespace={'svg'}"],
	['mathml', 'namespace="mathml"'],
	['svg-uri', 'namespace="http://www.w3.org/2000/svg"'],
	['mathml-uri', 'namespace="http://www.w3.org/1998/Math/MathML"'],
	['html-uri', 'namespace="http://www.w3.org/1999/xhtml"'],
	['case', 'namespace="SVG"'],
	['none', 'namespace'],
	['mixed', "namespace=\"s{'vg'}\""],
	['template', 'namespace={`svg`}']
]);
tags('css', 'css-value', [
	['injected', 'css="injected"'],
	['reference', 'css="inj&#101;cted"'],
	['external', 'css="external"'],
	['none', 'css'],
	['null', 'css={null}']
]);
const enabled = { experimental: { customRenderer: true } };
tags('renderer', 'custom-renderer-value', [
	['text', 'customRenderer="pkg/a"'],
	['string', "customRenderer={'pkg/a'}"],
	['null', 'customRenderer="{null}"'],
	['none', 'customRenderer'],
	['parentheses', "customRenderer={('pkg/a')}"],
	['parentheses-null', 'customRenderer={(null)}'],
	['boolean', 'customRenderer={true}'],
	['identifier', 'customRenderer={undefined}'],
	['mixed', 'customRenderer="pkg/{1}"'],
	['template', 'customRenderer={`pkg/a`}']
], enabled);

// ---- the compile option experimental.customRenderer -------------------------------------------------
{
	const text = '<svelte:options customRenderer="pkg/a" />\n\n<box>x</box>\n';
	const none = '<svelte:options customRenderer={null} />\n\n<p>x</p>\n';
	const spec = 'custom-renderer-disabled';
	add('disabled-absent', spec, 'customRenderer without the compile option', text);
	add('disabled-null', spec, 'customRenderer={null} without the compile option', none, { experimental: {} });
	add('disabled-empty', spec, 'customRenderer with the empty string as the compile option', text, { experimental: { customRenderer: '' } });
	add('disabled-empty-null', spec, 'customRenderer={null} with the empty string as the compile option', none, { experimental: { customRenderer: '' } });
	add('disabled-not', spec, 'customRenderer with a module name as the compile option', text, { experimental: { customRenderer: 'pkg/b' } });
}

// ---- the order of the checks ------------------------------------------------------------------------
/** @type {Array<[string, string, string?]>} */
const orders = [
	['name-kind', 'foo on:click={f}'],
	['kind-name', 'on:click={f} foo'],
	['name-content', 'foo', 'x'],
	['value-content', 'css="external"', 'x'],
	['value-kind', 'runes="x" {@attach f}'],
	['kind-value', '{...o} runes="x"'],
	['value-tag', 'namespace="x" tag'],
	['tag-value', 'tag namespace="x"'],
	['element-name', 'runes customElement="xa" foo'],
	['name-element', 'runes foo customElement="xa"']
];
for (const [name, tag, content] of orders) {
	const element = content ? `<svelte:options ${tag}>${content}</svelte:options>` : `<svelte:options ${tag} />`;
	add(`order-${name}`, 'check-order', element, element + P, {}, { reference: true });
}

// ---- the warnings -----------------------------------------------------------------------------------
{
	/** @type {Array<[string, string]>} */
	const modes = [
		['attribute', 'runes'],
		['rune', '']
	];
	const body = '<script>\n\tlet n = $state(1);\n</script>\n\n<p>{n}</p>\n';
	for (const [name, spec] of [['accessors', 'accessors-runes'], ['immutable', 'immutable-runes']]) {
		for (const [mode, runes] of modes)
			add(`${name}-${mode}`, spec, `${name}={false} in runes mode (${mode})`, `<svelte:options ${`${runes} `.trimStart()}${name}={false} />\n\n${mode === 'rune' ? body : '<p>x</p>\n'}`);
		add(`${name}-option`, spec, `${name} without a value and the compile option runes`, `<svelte:options ${name} />${P}`, { runes: true });
		add(`${name}-legacy`, spec, `${name} in legacy mode`, `<svelte:options ${name} />${P}`, name === 'accessors' ? { runes: false } : {});
	}
}
{
	const spec = 'missing-custom-element';
	const element = (/** @type {string} */ v) => `<svelte:options customElement${v} />${P}`;
	add('missing-tag', spec, 'customElement with a tag name without the compile option', element('="x-a"'));
	add('missing-null', spec, 'customElement={null} with the compile option false', element('={null}'), { customElement: false });
	add('missing-object', spec, 'customElement with an object literal without the compile option', element("={{ shadow: 'none' }}"));
	add('missing-function', spec, 'customElement with a function that returns false as the compile option', element('="x-a"'), { customElement: () => false }, { optionsText: '{ customElement: () => false }' });
	add('missing-true', spec, 'customElement with the compile option true', element('="x-a"'), { customElement: true });
	add('missing-no-attribute', spec, 'No customElement attribute with the compile option false', `<svelte:options runes />${P}`, { customElement: false });
}

// ---- the model -------------------------------------------------------------------------------------
/**
 * The answers of the JavaScript oracles. The reference parser gives no tree for a component with an
 * error of `<svelte:options>`; the expressions of its attributes are then described by `codesInput` alone, from
 * the abstract syntax of the model, and there is nothing else in these components that needs an answer.
 * @param {Case} c
 */
function facts(c) {
	try {
		return convert(c.source, c.options);
	} catch {
		return { syntax: { externals: [], fragments: [] }, static: { bound: [], sites: [] }, options: { runes: null, customElement: false, experimentalAsync: false } };
	}
}
const convs = cases.map(facts);
const items = cases.map((c, k) => {
	const it = astItem(c.source, { fragments: convs[k].syntax.fragments });
	return { ...it, declarations: declarations(c.source, it) };
});
const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
const inputs = cases.map((c, k) => {
	if (!asts[k].ok) throw new Error(`${c.name}: the model does not parse the source text: ${JSON.stringify(asts[k])}`);
	const component = asts[k].component;
	const input = codesInput({ ...convs[k], component, ...rekey(component, convs[k].syntax, convs[k].static) }, c.source, c.options, { filename: FILENAME, warnings: [] });
	return { ...input, es: convs[k].syntax.fragments.length ? extInput(input, c.source).es : [], renderer: rendererOption(c.options), side: sideTable(c.source) };
});
const outs = run('pkg-01-source-text-09', inputs);

// ---- the tests ------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
/** @type {string[]} */
const table = [];
const q = (/** @type {any} */ v) => JSON.stringify(v);
cases.forEach((c, k) => {
	const r = outs[k];
	if (!r.diagnostics) throw new Error(`${c.name}: ${r.error}`);
	const codes = (/** @type {string} */ s) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === s).map((/** @type {any} */ d) => d.code);
	const errors = codes('error');
	const warnings = codes('warning').sort();
	// `error` is one of the errors of the component, and there is no error of another rule without it
	if (r.error ? !errors.includes(r.error) : errors.length) throw new Error(`${c.name}: ${r.error} but ${errors}`);
	if (new Set(errors).size > 1 && !c.reference && !c.name.startsWith('duplicate-')) throw new Error(`${c.name}: more than one error: ${errors}`);
	const lines = [`\tspec: ${q([c.spec])}`, `\tdescription: ${q(`${c.what} (${r.mode} mode)`)}`];
	if (c.reference) lines.push(`\tlevel: 'reference'`);
	const opts = Object.keys(c.options).length ? [`\tcompileOptions: ${c.optionsText ?? q(c.options)}`] : [];
	if (r.error) lines.push(`\tkind: 'compile-error'`, ...opts, `\terror: { code: ${q(r.error)} }`);
	else lines.push(`\tkind: '${warnings.length ? 'compile-warning' : 'compile'}'`, ...opts, `\twarnings: ${q(warnings)}`);
	table.push(`${c.name}: ${r.mode} ${r.error ?? 'accepted'} ${warnings}`);
	files.set(`${c.name}/${FILENAME}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/01-source-text-09.js from the Lean model of <svelte:options>\n` +
			`// (formal/lean/SvelteElements/Pkg01SourceText09.lean, Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n${lines.join(',\n')}\n});\n`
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
