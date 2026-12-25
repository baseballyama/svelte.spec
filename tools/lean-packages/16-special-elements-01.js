#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-01) for the placement,
 * the uniqueness and the content of `svelte:window`, `svelte:document`, `svelte:body` and
 * `svelte:head` (sec-special-elements-early-errors) from the Lean model of the static semantics
 * (formal/lean/SvelteStatic, `svelte-model check-root-only`, which runs `check` and
 * `validateRootOnly`, the functions that the theorems of Pkg16SpecialElements01*.lean are about):
 *
 * - place-*: each element at each kind of place in the template (`placement_iff`);
 * - duplicate-*: two or three elements of one form at the same or at different places, in both
 *   orders, and pairs of different forms, which are not duplicates (`duplicate_iff`);
 * - content-*: contents of `svelte:window`, `svelte:document` and `svelte:body`, among them a
 *   single white space and a comment, and the ways to write no content (`no_content_iff`,
 *   `special_content`);
 * - top-level-*: every order of the four elements at the top level, with other nodes, scripts, a
 *   style sheet and `<svelte:options>` between them (`top_level_ok`);
 * - text-*: the source text of an element where it is not an element of the template.
 *
 * The component of the input is the abstract syntax that the model constructs from its own parse of
 * the source text (`svelte-model ast`); the answers of the JavaScript oracles come from
 * tools/lean-check/convert.js. The abstract syntax of convert.js must give the same codes. The
 * expected outcome is the error that ValidateRootOnlySpecialElement throws, and if it throws none,
 * the only error of `check`. The script also checks the hypothesis `DistinctSpans` of the theorems on
 * the abstract syntax of every test.
 *
 *   node tools/lean-packages/16-special-elements-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-16-special-elements-01';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

const KINDS = ['window', 'document', 'body', 'head'];
const CHILDLESS = ['window', 'document', 'body'];
const META = new Set(['svelte_meta_duplicate', 'svelte_meta_invalid_placement', 'svelte_meta_invalid_content']);

/** @typedef {{ name: string, source: string, options: any, spec: string[], description: string }} Case */
/** @type {Case[]} */
const cases = [];
const RUNES = { runes: true };
const LEGACY = { runes: false };
const IMPORT = `<script>\n\timport Child from './Child.svelte';\n\tconst c = true;\n\tconst list = [1];\n\tconst promise = null;\n</script>\n`;

/** The kinds of places in a template. @type {Array<[string, string, (x: string) => string, any?]>} */
const PLACES = [
	['element', 'inside a regular element', (x) => `<div>${x}</div>`],
	['deep-element', 'inside a regular element at depth 3', (x) => `<div><section><span>${x}</span></section></div>`],
	['paragraph', 'inside a p element, after a text', (x) => `<p>a${x}</p>`],
	['closed-implicitly', 'inside a li element that is closed implicitly', (x) => `<ul><li>a${x}<li>b</li></ul>`],
	['component', 'inside a component', (x) => `<Child>${x}</Child>`],
	['if', 'inside an if block', (x) => `{#if c}${x}{/if}`],
	['else-if', 'inside an else if branch', (x) => `{#if c}a{:else if !c}${x}{/if}`],
	['else', 'inside the else fragment of an if block', (x) => `{#if c}a{:else}${x}{/if}`],
	['each', 'inside an each block', (x) => `{#each list as item}${x}{item}{/each}`],
	['each-else', 'inside the else fragment of an each block', (x) => `{#each list as item}{item}{:else}${x}{/each}`],
	['await', 'inside the pending fragment of an await block', (x) => `{#await promise}${x}{:then v}{v}{/await}`],
	['then', 'inside the then fragment of an await block', (x) => `{#await promise}a{:then v}${x}{v}{/await}`],
	['then-opening', 'inside an await block with then in its opening tag', (x) => `{#await promise then v}${x}{v}{/await}`],
	['catch', 'inside the catch fragment of an await block', (x) => `{#await promise}a{:catch e}${x}{e}{/await}`],
	['key', 'inside a key block', (x) => `{#key c}${x}{/key}`],
	['snippet', 'inside a snippet block', (x) => `{#snippet s()}${x}{/snippet}`],
	['component-snippet', 'inside a snippet block in a component', (x) => `<Child>{#snippet children()}${x}{/snippet}</Child>`],
	['boundary', 'inside svelte:boundary', (x) => `<svelte:boundary>${x}</svelte:boundary>`],
	['svelte-element', 'inside svelte:element', (x) => `<svelte:element this={'div'}>${x}</svelte:element>`],
	['svelte-component', 'inside svelte:component', (x) => `<svelte:component this={Child}>${x}</svelte:component>`, LEGACY],
	['svelte-fragment', 'inside svelte:fragment', (x) => `<Child><svelte:fragment>${x}</svelte:fragment></Child>`, LEGACY],
	['svelte-self', 'inside svelte:self', (x) => `{#if c}<svelte:self>${x}</svelte:self>{/if}`, LEGACY],
	['slot', 'inside the default content of a slot element', (x) => `<slot>${x}</slot>`, LEGACY]
];

/**
 * Another root-only element as the place, of a form other than `k`. In a childless one the misplaced
 * element is also content; the placement error is thrown first.
 * @param {string} k @returns {typeof PLACES}
 */
const metaPlaces = (k) => KINDS.filter((o) => o !== k).map((o) => [`svelte-${o}`, `inside svelte:${o}`, (x) => `<svelte:${o}>${x}</svelte:${o}>`]);

// ---- placement ----------------------------------------------------------------------------------
for (const k of KINDS) {
	const el = `<svelte:${k} />`;
	for (const [key, where, write, options] of [...PLACES, ...metaPlaces(k)])
		cases.push({ name: `place-${k}-${key}`, source: `${IMPORT}\n${write(el)}\n`, options: options ?? RUNES, spec: [`svelte-${k}.placement`], description: `svelte:${k} ${where}` });
	for (const [mode, options] of [['runes', RUNES], ['legacy', LEGACY]])
		cases.push({ name: `place-${k}-top-${mode}`, source: `${IMPORT}\n<p>a</p>\n${el}\n<p>b</p>\n`, options, spec: [`svelte-${k}.placement`, 'svelte-window.top-level-ok'], description: `svelte:${k} at the top level in ${mode} mode` });
	cases.push({ name: `place-${k}-element-legacy`, source: `${IMPORT}\n<div>${el}</div>\n`, options: LEGACY, spec: [`svelte-${k}.placement`], description: `svelte:${k} inside a regular element in legacy mode` });
}

// ---- duplicates ---------------------------------------------------------------------------------
for (const k of KINDS) {
	const el = `<svelte:${k} />`;
	const spec = [`svelte-${k}.duplicate`];
	const both = [`svelte-${k}.placement`, ...spec];
	const add = (/** @type {string} */ key, /** @type {string} */ template, /** @type {string} */ what, /** @type {any} */ options = RUNES, specs = spec) =>
		cases.push({ name: `duplicate-${k}-${key}`, source: `${IMPORT}\n${template}\n`, options, spec: specs, description: `svelte:${k}: ${what}` });
	add('adjacent', `${el}${el}`, 'two next to each other');
	add('adjacent-legacy', `${el}${el}`, 'two next to each other in legacy mode', LEGACY);
	add('separated', `${el}\n<p>a</p>\n{#if c}b{/if}\n${el}`, 'two at the top level with other nodes between them');
	add('three', `${el}\n${el}\n${el}`, 'three at the top level');
	add('end-tag', `<svelte:${k}></svelte:${k}>\n${el}`, 'one with an end tag and one that is self-closing');
	add('second-nested-in-first', `<svelte:${k}>${el}</svelte:${k}>`, 'the second in the content of the first');
	for (const [key, where, write, options] of [...PLACES, ...metaPlaces(k)]) add(`then-${key}`, `${el}\n${write(el)}`, `one at the top level, then one ${where}`, options);
	add('nested-first', `<div>${el}</div>\n${el}`, 'one inside a regular element, then one at the top level: the first is misplaced', RUNES, both);
	add('nested-both', `<div>${el}</div>\n{#if c}${el}{/if}`, 'two misplaced ones: the first is not a duplicate', RUNES, both);
	for (const other of KINDS)
		if (other !== k) {
			add(`and-${other}`, `${el}\n<svelte:${other} />`, `one, and one svelte:${other}, whose tag names are tracked separately`);
			add(`and-${other}-misplaced`, `${el}\n<div><svelte:${other} /></div>`, `one, and one misplaced svelte:${other}, which is not a duplicate`, RUNES, [`svelte-${other}.placement`, ...spec]);
		}
}

// ---- content ------------------------------------------------------------------------------------
for (const k of CHILDLESS) {
	const spec = [`svelte-${k}.no-content`];
	/** @type {Array<[string, string, string, any?]>} */
	const contents = [
		['space', ' ', 'one space'],
		['newline', '\n', 'a line break'],
		['tab', '\t', 'a tab'],
		['text', 'a', 'a text'],
		['reference', '&nbsp;', 'a character reference'],
		['comment', '<!-- a -->', 'a comment'],
		['empty-comment', '<!---->', 'an empty comment'],
		['comments', '\n<!-- a -->\n', 'a comment between white space'],
		['element', '<p>a</p>', 'a regular element'],
		['component', '<Child />', 'a component'],
		['expression', '{c}', 'an expression tag'],
		['html', '{@html c}', 'an html tag'],
		['debug', '{@debug c}', 'a debug tag'],
		['svelte-element', "<svelte:element this={'div'} />", 'a svelte:element'],
		['key', '{#key c}a{/key}', 'a key block'],
		['await', '{#await promise}a{/await}', 'an await block'],
		['if', '{#if c}a{/if}', 'an if block'],
		['if-false', '{#if c}{/if}', 'an if block without content'],
		['each', '{#each list as item}{item}{/each}', 'an each block'],
		['snippet', '{#snippet s()}a{/snippet}', 'a snippet block']
	];
	for (const [key, content, what] of contents)
		cases.push({ name: `content-${k}-${key}`, source: `${IMPORT}\n<svelte:${k}>${content}</svelte:${k}>\n`, options: RUNES, spec, description: `The content of svelte:${k} is ${what}` });
	cases.push({ name: `content-${k}-space-legacy`, source: `${IMPORT}\n<svelte:${k}> </svelte:${k}>\n`, options: LEGACY, spec, description: `The content of svelte:${k} is one space in legacy mode` });
	cases.push({ name: `content-${k}-attribute`, source: `${IMPORT}\n<svelte:${k} onclick={() => {}}> </svelte:${k}>\n`, options: RUNES, spec, description: `The content of svelte:${k} with an event attribute is one space` });
	/** @type {Array<[string, string, string]>} */
	const empty = [
		['end-tag', `<svelte:${k}></svelte:${k}>`, 'an end tag immediately after the start tag'],
		['self-closing', `<svelte:${k}/>`, 'a self-closing tag'],
		['start-tag-space', `<svelte:${k} ></svelte:${k}>`, 'white space inside the start tag'],
		['end-tag-space', `<svelte:${k}></svelte:${k} >`, 'white space inside the end tag'],
		['attribute-end-tag', `<svelte:${k} onclick={() => {}}></svelte:${k}>`, 'an event attribute and an end tag'],
		['tag-comment', `<svelte:${k} /* a */></svelte:${k}>`, 'a comment inside the start tag']
	];
	for (const [key, template, what] of empty)
		cases.push({ name: `content-${k}-empty-${key}`, source: `${IMPORT}\n${template}\n`, options: RUNES, spec, description: `svelte:${k} without content, written with ${what}` });
}

// ---- one of each at the top level -----------------------------------------------------------------
{
	/** @type {(xs: string[]) => string[][]} */
	const permutations = (xs) => (xs.length ? xs.flatMap((x, i) => permutations([...xs.slice(0, i), ...xs.slice(i + 1)]).map((p) => [x, ...p])) : [[]]);
	/** @type {Record<string, string>} */
	const written = {
		window: '<svelte:window onresize={() => {}} />',
		document: '<svelte:document></svelte:document>',
		body: '<svelte:body />',
		head: '<svelte:head><title>t</title></svelte:head>'
	};
	const between = [
		'<p>a</p>\n',
		'<script>\n\tlet x = 1;\n</script>\n',
		'{#if true}b{/if}',
		'<style>\n\tp {\n\t\tcolor: red;\n\t}\n</style>\n',
		'<!-- c -->\n',
		'<script module>\n\tlet y = 1;\n</script>\n',
		'text {1 + 1}\n',
		'<svelte:options runes={true} />\n'
	];
	permutations(KINDS).forEach((order, n) => {
		const parts = order.flatMap((k, i) => [between[(n + 2 * i) % between.length], between[(n + 2 * i + 1) % between.length], written[k] + (i % 2 ? '' : '\n')]);
		cases.push({ name: `top-level-${order.join('-')}`, source: parts.join(''), options: {}, spec: ['svelte-window.top-level-ok'], description: `One of each root-only special element at the top level, in the order ${order.join(', ')}, between other nodes, scripts, a style sheet and svelte:options` });
	});
	permutations(KINDS)
		.filter((_, n) => n % 5 === 0)
		.forEach((order) =>
			cases.push({ name: `top-level-adjacent-${order.join('-')}`, source: `${order.map((k) => `<svelte:${k} />`).join('')}\n`, options: {}, spec: ['svelte-window.top-level-ok'], description: `Only root-only special elements, in the order ${order.join(', ')}` })
		);
}

// ---- where the text of an element is not an element -----------------------------------------------
for (const k of KINDS) {
	const el = `<svelte:${k} />`;
	const spec = [`svelte-${k}.duplicate`, `svelte-${k}.placement`];
	cases.push({ name: `text-${k}-comment`, source: `${el}\n<!-- ${el} -->\n<p>a</p>\n`, options: RUNES, spec, description: `The text of a second svelte:${k} in a comment is not an element` });
	cases.push({ name: `text-${k}-string`, source: `<script>\n\tconst s = '${el}';\n</script>\n\n${el}\n<p title="${el}">{s}</p>\n`, options: RUNES, spec, description: `The text of a second svelte:${k} in a string and in an attribute value is not an element` });
}

// ---- the model ------------------------------------------------------------------------------------
/** @param {Case} c */
function facts(c) {
	try {
		return convert(c.source, c.options);
	} catch (e) {
		// the reference parser rejects these elements before there is an AST (convert.js)
		if (!META.has(/** @type {any} */ (e).code)) throw e;
		return convert(c.source, c.options, { metaPlaceholders: true });
	}
}
const inputs = cases.map(facts);
const parsed = await runAst(
	cases.map((c, k) => astItem(c.source, { fragments: inputs[k].syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);
/** @param {any[]} xs */
const run = (xs) => JSON.parse(execFileSync(BIN, ['check-root-only'], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));
const outs = run(
	parsed.map((p, k) => {
		if (!p.ok) throw new Error(`${cases[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
		return { ...inputs[k], component: p.component };
	})
);
const other = run(inputs);

/** The spans of all elements of a template. @param {any} x @param {string[]} out */
function elementSpans(x, out = []) {
	if (Array.isArray(x)) for (const y of x) elementSpans(y, out);
	else if (x && typeof x === 'object') {
		if (Array.isArray(x.attributes) && x.form) out.push(`${x.span.start}-${x.span.stop}`);
		for (const y of Object.values(x)) elementSpans(y, out);
	}
	return out;
}
parsed.forEach((p, k) => {
	const spans = elementSpans([p.component.fragment, p.component.options]);
	if (!spans.length) throw new Error(`${cases[k].name}: no element found`);
	if (new Set(spans).size !== spans.length) throw new Error(`${cases[k].name}: two elements have the same span (DistinctSpans)`);
});

/** The code of the outcome of a component, or `compile`. @param {any} r @param {string} name */
function outcome(r, name) {
	if (r.error) throw new Error(`${name}: ${r.error}`);
	const errors = new Set(r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code));
	if (r.thrown) {
		if (!errors.has(r.thrown.code)) throw new Error(`${name}: check does not report ${r.thrown.code} (validate_some)`);
		return r.thrown.code;
	}
	if (errors.has('svelte_meta_duplicate') || errors.has('svelte_meta_invalid_placement')) throw new Error(`${name}: nothing thrown (validate_none_iff)`);
	// the specification does not order the other early errors
	if (errors.size > 1) throw new Error(`${name}: several codes: ${[...errors]}`);
	return [...errors][0] ?? 'compile';
}

const CHILD = `<script>\n\tlet { children } = $props();\n</script>\n\n{@render children?.()}\n`;
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const code = outcome(outs[k], c.name);
	const code2 = outcome(other[k], c.name);
	if (code !== code2) throw new Error(`${c.name}: the abstract syntax of convert.js gives ${code2}, that of the model ${code}`);
	stats[code] = (stats[code] ?? 0) + 1;
	const options = Object.keys(c.options).length ? `,\n\tcompileOptions: ${JSON.stringify(c.options)}` : '';
	const result = code === 'compile' ? `\tkind: 'compile'${options}\n` : `\tkind: 'compile-error'${options},\n\terror: { code: '${code}' }\n`;
	files.set(`${c.name}/main.svelte`, c.source);
	if (c.source.includes('./Child.svelte')) files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/16-special-elements-01.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic, Annex D, \`check-root-only\`). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n${result}});\n`
	);
});

// ---- the files ------------------------------------------------------------------------------------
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
	console.log(`${NAME}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: cases.length, ...stats }, null, 1));
}
