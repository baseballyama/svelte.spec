#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-02) for the attributes and
 * directives of `svelte:window`, `svelte:document`, `svelte:body` and `svelte:head`, the title
 * element, the `this` attribute of `svelte:element` and the attributes of `svelte:boundary` from the
 * Lean model of the static semantics (formal/lean/SvelteStatic). The expected codes are those of
 * `svelte-model check` (the function that the theorems of Pkg16SpecialElements02*.lean are about),
 * and `svelte-model check-codes` must report no other error:
 *
 * - host-*: the attributes that are errors, one per kind of item and of value, and the event
 *   attributes, directives and attachments that are accepted;
 * - head-*, title-*: items and nodes that are errors, the places where a `title` element is a title
 *   element, and those where it is a regular element;
 * - element-*: the forms of `this`, with the exact warnings, and `bind:this` in both orders;
 * - boundary-*: the names and the values.
 *
 * Each test has one error, because the specification does not order the early errors; the accepted
 * forms are combined.
 *
 * The component of the input is the abstract syntax that the model constructs from its own parse of
 * the source text (`svelte-model ast`); the answers of the JavaScript oracles come from
 * tools/lean-check/convert.js. The abstract syntax of convert.js must give the same codes
 * (except for svelte_element_missing_this, which the reference parser throws). The script also checks
 * the hypothesis `DistinctPlaces` of the theorems (the elements have different spans).
 *
 *   node tools/lean-packages/16-special-elements-02.js [--check]
 *
 * The tests with a title in a slot element need the model with the patch of `Ctx.isTitleElement` that
 * the package comes with (`Ctx.enclosing`).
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
const NAME = '90-formal-pkg-16-special-elements-02';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/**
 * `expect` is the outcome that the requirements state, written by hand: a code, or `ok`. It is only
 * compared with the answer of the model.
 * @typedef {{ name: string, source: string, options: any, spec: string[], description: string, expect: string }} Case
 */
/** @type {Case[]} */
const cases = [];
const RUNES = { runes: true };
const LEGACY = { runes: false };
/** The names that the templates use. */
const SCRIPT = `<script>
	import Child from './Child.svelte';
	let h = () => {};
	let onkeydown = h, onerror = h, failed = null, pending = null, title = 'a';
	let tag = 'div', c = true, list = [1], promise = null, o = {};
</script>
`;
/**
 * @param {string} name @param {string} template @param {string} expect @param {string | string[]} spec
 * @param {string} description @param {any} [options]
 */
const add = (name, template, expect, spec, description, options = RUNES) =>
	cases.push({ name, source: `${SCRIPT}\n${template}\n`, options, spec: [spec].flat(), description, expect });

// ---- window, document, body -----------------------------------------------------------------------
/** The items that are errors. @type {Array<[string, string, string]>} */
const ILLEGAL = [
	['spread', '{...o}', 'a spread attribute'],
	['not-on', 'title={h}', 'an attribute with an expression value whose name does not start with on'],
	['on-text', 'onkeydown="a"', 'an attribute whose name starts with on, with a text value'],
	['on-no-value', 'onkeydown', 'an attribute whose name starts with on, without a value'],
	['on-chunks', 'onkeydown="{h}{h}"', 'an attribute whose name starts with on, with two chunks'],
	['upper-case', 'Onkeydown={h}', 'an attribute whose name starts with On'],
	['after-event', 'onkeydown={h} {title}', 'an event attribute, then a shorthand attribute whose name does not start with on']
];
/** Bindings to variables of the instance script. @type {Record<string, string[]>} */
const BINDINGS = {
	window: ['innerWidth', 'innerHeight', 'outerWidth', 'outerHeight', 'scrollX', 'scrollY', 'online', 'devicePixelRatio', 'this'],
	document: ['activeElement', 'fullscreenElement', 'pointerLockElement', 'visibilityState', 'this'],
	body: ['this']
};
for (const k of ['window', 'document', 'body']) {
	const code = k === 'body' ? 'svelte_body_illegal_attribute' : 'illegal_element_attribute';
	for (const [key, item, what] of ILLEGAL) add(`host-${k}-${key}`, `<svelte:${k} ${item} />`, code, `svelte-${k}.attributes`, `svelte:${k} with ${what}`);
	const ok = k === 'window' ? ['svelte-window.event-attributes-allowed', 'svelte-window.attributes'] : [`svelte-${k}.directives-allowed`, `svelte-${k}.attributes`];
	add(`host-${k}-event-attributes`, `<svelte:${k} {onkeydown} onkeyup={h} onclickcapture="{h}" onx='{h}' on={h} />`, 'ok', ok, `svelte:${k} with event attributes: shorthand, unquoted, quoted, with the capture suffix and with the name on`);
	const binds = BINDINGS[k].map((b, i) => `bind:${b}={${i % 2 ? `v${i}` : `o.v${i}`}}`).join(' ');
	const source = `<script>\n\tlet h = () => {};\n\tlet o = $state({}), ${BINDINGS[k].map((_, i) => `v${i} = $state()`).join(', ')};\n</script>\n\n<svelte:${k} onkeydown={h} ${binds} use:h use:h={o} {@attach h} />\n`;
	cases.push({ name: `host-${k}-directives`, source, options: RUNES, spec: [`svelte-${k}.directives-allowed`], description: `svelte:${k} with every valid binding, use: directives and an attachment`, expect: 'ok' });
	const legacy = `<script>\n\tlet h = () => {};\n\tlet o = {}, ${BINDINGS[k].map((_, i) => `v${i}`).join(', ')};\n</script>\n\n<svelte:${k} {@attach h} on:keydown={h} ${binds} use:h={o} onkeydown={h} />\n`;
	cases.push({ name: `host-${k}-directives-legacy`, source: legacy, options: LEGACY, spec: [`svelte-${k}.directives-allowed`], description: `svelte:${k} with every valid binding, a use: and an on: directive, an attachment and an event attribute in legacy mode`, expect: 'ok' });
	for (const [mode, options] of [['runes', RUNES], ['legacy', LEGACY]])
		add(`host-${k}-on-${mode}`, `<svelte:${k} on:keydown on:keyup={h} on:click|once|capture={h} use:h />`, 'ok', `svelte-${k}.directives-allowed`, `svelte:${k} with on: directives in ${mode} mode`, options);
}
add('host-window-legacy-text', '<svelte:window title="a" />', 'illegal_element_attribute', 'svelte-window.attributes', 'svelte:window with a text attribute in legacy mode', LEGACY);

// ---- svelte:head -----------------------------------------------------------------------------------
for (const [key, item, what, options] of /** @type {Array<[string, string, string, any?]>} */ ([
	['text', 'class="a"', 'an attribute'],
	['event', 'onclick={h}', 'an event attribute'],
	['spread', '{...o}', 'a spread attribute'],
	['use', 'use:h', 'a use: directive'],
	['bind', 'bind:this={o}', 'a bind:this directive', LEGACY],
	['attach', '{@attach h}', 'an attachment']
])) {
	add(`head-${key}`, `<svelte:head ${item}><meta name="a" /></svelte:head>`, 'svelte_head_illegal_attribute', 'svelte-head.attributes', `svelte:head with ${what}`, options);
	add(`title-attribute-${key}`, `<svelte:head><title ${item}>a</title></svelte:head>`, 'title_illegal_attribute', 'svelte-head.title.attributes', `A title element with ${what}`, options);
}

// ---- the content of title elements ------------------------------------------------------------------
for (const [key, content, what] of [
	['element', 'a<b>b</b>', 'a regular element'],
	['comment', 'a<!-- b -->', 'a comment'],
	['component', '<Child />', 'a component'],
	['if', '{#if c}a{/if}', 'an if block'],
	['each', '{#each list as x}{x}{/each}', 'an each block'],
	['key', '{#key c}a{/key}', 'a key block'],
	['await', '{#await promise}a{/await}', 'an await block'],
	['snippet', '{#snippet s()}a{/snippet}', 'a snippet block'],
	['html', '{tag}{@html tag}', 'an html tag'],
	['render', '{@render h()}', 'a render tag'],
	['debug', '{@debug c}', 'a debug tag']
])
	add(`title-content-${key}`, `<svelte:head><title>${content}</title></svelte:head>`, 'title_invalid_content', 'svelte-head.title.content', `The content of a title element has ${what}`);
add('title-ok', '<svelte:head>\n\t<title>a {tag} &amp; {c ? 1 : 2}\n</title>\n\t{#if c}<title></title>{/if}\n</svelte:head>', 'ok', ['svelte-head.title.content', 'svelte-head.title.attributes'], 'Title elements without attributes whose content is text and expression tags, or nothing');

// where a `title` element is a title element: only blocks, special elements and slot elements are between
for (const [key, where, write] of /** @type {Array<[string, string, (x: string) => string]>} */ ([
	['if', 'an if block', (x) => `{#if c}${x}{/if}`],
	['snippet', 'a snippet block', (x) => `{#snippet s()}${x}{/snippet}`],
	['boundary', 'svelte:boundary', (x) => `<svelte:boundary>${x}</svelte:boundary>`],
	['svelte-element', 'svelte:element', (x) => `<svelte:element this={tag}>${x}</svelte:element>`],
	['slot', 'a slot element', (x) => `<slot name="a">${x}</slot>`],
	['nested-slot', 'a slot element in a slot element with an attribute shadowrootmode, which is not a regular element', (x) => `<slot name="a" shadowrootmode="open"><slot>${x}</slot></slot>`],
	['svelte-component', 'svelte:component', (x) => `<svelte:component this={Child}>${x}</svelte:component>`],
	['svelte-self', 'svelte:self in an if block', (x) => `{#if c}<svelte:self>${x}</svelte:self>{/if}`],
	['component', 'a component', (x) => `<Child>${x}</Child>`],
	['if-in-component', 'an if block in a component', (x) => `<Child>{#if c}${x}{/if}</Child>`],
	['slot-in-component', 'a slot element in a component', (x) => `<Child><slot>${x}</slot></Child>`],
	['regular-slot', 'a slot element that is a regular element (in an element with shadowrootmode)', (x) => `<template shadowrootmode="open"><slot>${x}</slot></template>`],
	['noscript', 'a regular element', (x) => `<noscript>${x}</noscript>`],
	['svg', 'an svg element', (x) => `<svg>${x}</svg>`]
])) {
	const regular = ['component', 'if-in-component', 'slot-in-component', 'regular-slot', 'noscript', 'svg'].includes(key);
	const spec = regular ? 'svelte-head.title.regular-elsewhere' : 'svelte-head.title.attributes';
	add(`title-in-${key}`, `<svelte:head>${write(`<title class="a">${regular ? '<!-- a -->{@html tag}' : 'a'}</title>`)}</svelte:head>`, regular ? 'ok' : 'title_illegal_attribute', spec, `A title element with an attribute${regular ? ', a comment and an html tag' : ''} in ${where} in svelte:head`);
}
add('title-content-in-slot', '<svelte:head><slot>{#if c}<title>a<!-- b --></title>{/if}</slot></svelte:head>', 'title_invalid_content', 'svelte-head.title.content', 'The content of a title element in an if block in a slot element in svelte:head has a comment');
add('title-outside', '<svg><title class="a" {...o} use:h {@attach h}><!-- a -->{@html tag}</title></svg>\n{#if c}<title id="a">{#if c}a{/if}</title>{/if}', 'ok', 'svelte-head.title.regular-elsewhere', 'title elements outside svelte:head, with attributes, directives, comments and blocks');

// ---- svelte:element -----------------------------------------------------------------------------------
{
	const missing = 'svelte-element.missing-this';
	add('element-missing', '<svelte:element></svelte:element>', 'svelte_element_missing_this', missing, 'svelte:element without attributes');
	add('element-missing-other', '<svelte:element {...o} is={tag} {@attach h}></svelte:element>', 'svelte_element_missing_this', missing, 'svelte:element with other attributes and a spread attribute only');
	add('element-missing-bind', '<svelte:element bind:this={o} />', 'svelte_element_missing_this', [missing, 'svelte-element.bind-this-ok'], 'svelte:element with bind:this and without a this attribute', LEGACY);
	add('element-no-value', '<svelte:element this></svelte:element>', 'svelte_element_missing_this', missing, 'svelte:element with a this attribute without a value');
	add('element-missing-case', '<svelte:element This={tag}></svelte:element>', 'svelte_element_missing_this', missing, 'svelte:element with an attribute named This');
	const warn = 'svelte-element.invalid-this-warning';
	const none = 'svelte-element.expression-no-warning';
	add('element-text', '<svelte:element this="div" />', 'ok', [warn, missing], 'svelte:element whose this attribute is a text');
	add('element-chunks', '<svelte:element this="h{list[0]}" />\n<svelte:element this={tag}{tag} />', 'ok', warn, 'Two svelte:element elements whose this attribute has two chunks, quoted and unquoted');
	add('element-empty', '<svelte:element this="" />', 'ok', warn, 'svelte:element whose this attribute is an empty text');
	add('element-ignored', '<!-- svelte-ignore svelte_element_invalid_this -->\n<svelte:element class="a" this=div />', 'ok', warn, 'svelte:element whose this attribute is an unquoted text, after a svelte-ignore comment');
	add('element-expression', `<svelte:element this={tag} />\n<svelte:element this="{tag}" />\n<svelte:element this='{"div"}' />\n<svelte:element this={\`h\${1}\`} />`, 'ok', none, 'svelte:element elements whose this attribute is a single expression, unquoted and quoted');
	for (const [mode, options] of [['runes', RUNES], ['legacy', LEGACY]])
		cases.push({ name: `element-bind-this-${mode}`, source: `<script>\n\tlet tag = 'div';\n\tlet a${mode === 'runes' ? ' = $state()' : ''}, b${mode === 'runes' ? ' = $state({})' : ' = {}'};\n</script>\n\n<svelte:element this={tag} bind:this={a} />\n<svelte:element bind:this={b.c} class="a" this={tag} />\n`, options, spec: ['svelte-element.bind-this-ok'], description: `svelte:element with this and bind:this, in both orders, in ${mode} mode`, expect: 'ok' });
}

// ---- svelte:boundary ---------------------------------------------------------------------------------
for (const [key, item, what, options] of /** @type {Array<[string, string, string, any?]>} */ ([
	['spread', '{...o}', 'a spread attribute'],
	['upper-case', 'onError={h}', 'the attribute onError'],
	['event', 'onclick={h}', 'another event attribute'],
	['prefix', 'fail={h}', 'an attribute whose name is a prefix of failed'],
	['after', '{onerror} {title}', 'onerror, then another attribute'],
	['use', 'use:h', 'a use: directive'],
	['on', 'on:error={h}', 'an on: directive', LEGACY],
	['bind', 'bind:this={o}', 'a bind:this directive', LEGACY],
	['attach', '{@attach h}', 'an attachment']
]))
	add(`boundary-${key}`, `<svelte:boundary ${item}>a</svelte:boundary>`, 'svelte_boundary_invalid_attribute', 'svelte-boundary.invalid-attribute', `svelte:boundary with ${what}`, options);
for (const [key, item, what] of [
	['no-value', 'onerror', 'onerror without a value'],
	['text', 'failed="a"', 'failed with a text value'],
	['empty', 'pending=""', 'pending with an empty text value'],
	['chunks', 'onerror="{h}{h}"', 'onerror with two expressions'],
	['text-chunk', '{onerror} pending="{h} "', 'a valid onerror, then pending with an expression and white space']
])
	add(`boundary-value-${key}`, `<svelte:boundary ${item}>a</svelte:boundary>`, 'svelte_boundary_invalid_attribute_value', 'svelte-boundary.invalid-attribute-value', `svelte:boundary with ${what}`);
for (const [key, options] of /** @type {Array<[string, any]>} */ ([['', RUNES], ['-legacy', LEGACY]]))
	add(`boundary-ok${key}`, `<svelte:boundary {onerror} {failed} {pending}>a</svelte:boundary>
<svelte:boundary pending="{h}" onerror="{h}" failed={h}>a</svelte:boundary>
{#if c}<div><svelte:boundary failed='{failed}'>a</svelte:boundary></div>{/if}
<svelte:boundary>a</svelte:boundary>
<svelte:boundary />`, 'ok', 'svelte-boundary.attributes-ok', `svelte:boundary with onerror, failed and pending, each a single expression, and without attributes, in ${key ? 'legacy' : 'runes'} mode`, options);

// ---- the model ------------------------------------------------------------------------------------
/**
 * The reference parser rejects a `svelte:element` without `this` before there is an AST. The answers
 * of the oracles then come from the source text with a regular element of a name of the same length;
 * there is no abstract syntax of convert.js to compare.
 */
const PARSE_ERROR = 'svelte_element_missing_this';
const inputs = cases.map((c) => {
	try {
		return convert(c.source, c.options);
	} catch (e) {
		if (/** @type {any} */ (e).code !== PARSE_ERROR || c.expect !== PARSE_ERROR) throw e;
		return convert(c.source.replaceAll('svelte:element', 'svelte-element'), c.options);
	}
});
const parsed = await runAst(
	cases.map((c, k) => astItem(c.source, { fragments: inputs[k].syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);
/** @param {string} command @param {any[]} xs */
const run = (command, xs) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));
const own = parsed.map((p, k) => {
	if (!p.ok) throw new Error(`${cases[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
	return { ...inputs[k], component: p.component };
});
const outs = run('check', own);
const other = run('check', inputs);
const all = run('check-codes', own);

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
	if (new Set(spans).size !== spans.length) throw new Error(`${cases[k].name}: two elements have the same span (DistinctPlaces)`);
});

/** The codes of one severity. @param {any} r @param {string} severity @param {string} name @returns {string[]} */
function codes(r, severity, name) {
	if (r.error) throw new Error(`${name}: ${r.error}`);
	return r.diagnostics.filter((/** @type {any} */ d) => d.severity === severity).map((/** @type {any} */ d) => d.code).sort();
}

const CHILD = `<script>\n\tlet { children } = $props();\n</script>\n\n{@render children?.()}\n`;
const WARNING = 'svelte_element_invalid_this';
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
/** @type {string[]} */
const unexpected = [];
cases.forEach((c, k) => {
	const errors = [...new Set(codes(outs[k], 'error', c.name))];
	const warnings = codes(outs[k], 'warning', c.name);
	const codes2 = [...new Set(codes(other[k], 'error', c.name)), ...codes(other[k], 'warning', c.name)];
	const codes3 = [...new Set(codes(all[k], 'error', c.name))];
	const result = errors.length > 1 ? `several codes ${errors}` : (errors[0] ?? 'ok');
	if (result !== c.expect) return void unexpected.push(`${c.name}: ${result}, not ${c.expect}`);
	if (c.expect !== PARSE_ERROR && codes2.join() !== [...errors, ...warnings].join()) return void unexpected.push(`${c.name}: the abstract syntax of convert.js gives ${codes2}, that of the model ${[...errors, ...warnings]}`);
	if (codes3.join() !== errors.join()) return void unexpected.push(`${c.name}: check-codes gives ${codes3}, check ${errors}`);
	stats[result] = (stats[result] ?? 0) + 1;
	const options = Object.keys(c.options).length ? `,\n\tcompileOptions: ${JSON.stringify(c.options)}` : '';
	let body = '';
	if (errors.length) body = `\tkind: 'compile-error'${options},\n\terror: { code: '${errors[0]}' }\n`;
	else {
		// the exact warnings where the warning of the package is concerned
		const kind = warnings.includes(WARNING) ? 'compile-warning' : 'compile';
		body = `\tkind: '${kind}'${options}${c.name.startsWith('element-') ? `,\n\twarnings: ${JSON.stringify(warnings)}` : ''}\n`;
	}
	files.set(`${c.name}/main.svelte`, c.source);
	if (c.source.includes('./Child.svelte')) files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/16-special-elements-02.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic, Annex D, \`check\`). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n${body}});\n`
	);
});
if (unexpected.length) throw new Error(unexpected.join('\n'));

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
