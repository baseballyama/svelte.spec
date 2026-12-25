#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-11-bindings-03) for the names and the targets
 * of bindings (sec-bind-targets-early-errors) from the Lean model
 * (formal/lean/SvelteStatic/Pkg11Bindings03*.lean). The theorems are on `checkAllScoped`, the function
 * that the command `svelte-model check-codes` runs, which this script calls. The names of the tests
 * start with the last part of the requirement:
 *
 * - `<requirement>--*`: a component that breaks the requirement, alone;
 * - `<requirement>--accepted*`: what the requirement allows, together in one component.
 *
 * tools/gen-lean-static-codes-tests.js already generates 24 of the 47 binding names on many elements.
 * The tests here are those that it does not have: every name of the table on an element that it is
 * valid on and on one that it is not, every SVG element name (both lists are read from the
 * specification), SVG elements, valueless and mixed values, names that differ in case, spread
 * attributes, the order of the rules, and elements in blocks.
 *
 * The input is the abstract syntax that the model constructs from its own parse, with the oracle answers
 * of tools/lean-check. The script fails if the model reports two error codes for a component, and if a
 * case named `accepted` is rejected or another one is accepted.
 *
 * Not generated, because the reference has a defect: a binding name that is a property of
 * `Object.prototype` (`<div bind:toString={v}>`), which it does not reject with `bind_invalid_name`.
 *
 *   node tools/lean-packages/11-bindings-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput } from '../lean-check/codes.js';
import { declarations } from '../lean-check/unified.js';
import { run } from '../lean-check/unified-run.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-11-bindings-03';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

/** @typedef {{ name: string, req: string, source: string, options: any, what: string }} Case */
/** @type {Case[]} */
const cases = [];

/**
 * @param {string} req the last part of the requirement id
 * @param {string} name @param {string} markup @param {string} what @param {any} [options]
 */
function add(req, name, markup, what, options = { runes: true }) {
	const names = ['v', 'type', 'multiple', 'contenteditable', 'o'].filter((n) => n === 'v' || new RegExp(`\\{(\\.\\.\\.)?${n}\\}`).test(markup));
	const value = (/** @type {string} */ n) => (n === 'o' ? '{ x: 1 }' : n === 'v' ? '' : "'a'");
	const lines = [
		...(markup.includes('Child') ? ["import Child from './Child.svelte';"] : []),
		...names.map((n) => (options.runes ? `let ${n} = $state(${value(n)});` : `let ${n}${value(n) && ` = ${value(n)}`};`))
	];
	cases.push({
		name: `${req}--${name}`,
		req: `bind.target.${req}`,
		source: `<script>\n${lines.join('\n').replace(/^/gm, '\t')}\n</script>\n\n${markup}\n`,
		options,
		what
	});
}

// ---- bind.target.unknown-name ------------------------------------------------------------------
add('unknown-name', 'case', '<div bind:clientwidth={v}></div>', 'a binding name in lower case');
add('unknown-name', 'case-first', '<input bind:Value={v} />', 'a binding name with an upper-case first letter');
add('unknown-name', 'colon', '<input bind:value:x={v} />', 'a binding name with a further colon');
add('unknown-name', 'window', '<svelte:window bind:scroll={v} />', 'an unknown name on `svelte:window`');
add('unknown-name', 'custom-element', '<my-element bind:prop={v}></my-element>', 'an unknown name on a custom element');

// ---- bind.target.valid-elements ----------------------------------------------------------------
add('valid-elements', 'dynamic-element', '<svelte:element this="input" bind:value={v} />', '`bind:value` on `svelte:element`, whose tag is `input`');
add('valid-elements', 'custom-element', '<my-input bind:value={v}></my-input>', '`bind:value` on a custom element');
add('valid-elements', 'nested', '{#if v}{#each [1] as x}<p>{x}<audio bind:videoWidth={v}></audio></p>{/each}{/if}', 'a binding for `video` on `audio`, in blocks');
add('valid-elements', 'window-on-document', '<svelte:document bind:innerWidth={v} />', 'a binding for `svelte:window` on `svelte:document`');
add('valid-elements', 'before-type', '<input type bind:open={v} />', 'a binding for `details` on an `input` that also breaks the rule for its `type` attribute');
add(
	'valid-elements',
	'accepted',
	'<svelte:window bind:online={v} />\n<svelte:document bind:visibilityState={v} />\n<textarea bind:value={v}></textarea>\n<details bind:open={v}><summary>a</summary></details>\n{#each [1] as x}<video bind:videoWidth={v} bind:paused={v} muted title={x}></video>{/each}\n<audio bind:readyState={v}></audio>\n<img alt="a" bind:naturalHeight={v} />',
	'restricted bindings on their elements'
);

// ---- bind.target.invalid-elements --------------------------------------------------------------
add('invalid-elements', 'window', '<svelte:window bind:contentRect={v} />', 'a dimension binding on `svelte:window`');
add('invalid-elements', 'document', '<svelte:document bind:textContent={v} />', '`bind:textContent` on `svelte:document`, which also has no `contenteditable` attribute');

// ---- bind.target.general -----------------------------------------------------------------------
add(
	'general',
	'accepted',
	'<svelte:window bind:focused={v} bind:this={v} />\n<svelte:document bind:focused={v} bind:this={v} />\n<svelte:body bind:focused={v} bind:this={v} bind:clientHeight={v} bind:offsetWidth={v} />\n<svelte:element this={"p"} bind:focused={v} bind:this={v} bind:offsetWidth={v} />\n<my-element bind:contentRect={v} bind:offsetWidth={v} bind:this={v}></my-element>\n<svg><g bind:focused={v} bind:borderBoxSize={v} /></svg>\n<math><mi bind:clientWidth={v} bind:offsetWidth={v} bind:this={v}>x</mi></math>',
	'bindings that are valid on any element, on special elements, a custom element, and SVG and MathML elements'
);

// ---- bind.target.input-type --------------------------------------------------------------------
add('input-type', 'valueless-value', '<input type bind:value={v} />', 'a `type` attribute without a value, with `bind:value`');
add('input-type', 'valueless-checked', '<input type bind:checked={v} />', 'a `type` attribute without a value, with `bind:checked`');
add('input-type', 'mixed', '<input type="a{v}" bind:indeterminate={v} />', 'a `type` attribute with text and an expression tag');
add('input-type', 'shorthand', '<input {type} bind:clientWidth={v} />', 'a shorthand `type` attribute, with a dimension binding');
add('input-type', 'quoted', '<input bind:files={v} type="{v}" />', 'a `type` attribute with a quoted expression tag, after `bind:files`');
add('input-type', 'before-contenteditable', '<input type={v} bind:innerHTML={v} />', 'a dynamic `type` attribute, with `bind:innerHTML` and no `contenteditable` attribute');
add(
	'input-type',
	'accepted',
	'<input type={v} bind:value={v} />\n<input type="a{v}" bind:value={v} />\n<input {type} bind:this={v} />\n<input type bind:this={v} />\n<input type="" bind:value={v} bind:focused={v} />\n<input type="number" bind:indeterminate={v} />\n<div type={v} bind:focused={v}></div>',
	'a dynamic `type` with `bind:value` and `bind:this`, a valueless one with `bind:this`, static ones, and a dynamic one on another element'
);

// ---- bind.target.checked-type, bind.target.files-type ------------------------------------------
for (const [name, other, want] of [
	['checked', 'radio', 'checkbox'],
	['files', 'text', 'file']
]) {
	const cap = want[0].toUpperCase() + want.slice(1);
	add(`${name}-type`, 'none', `<input bind:${name}={v} />`, `\`bind:${name}\` without a \`type\` attribute`);
	add(`${name}-type`, 'other', `<input type=${other} bind:${name}={v} />`, `\`bind:${name}\` with the type \`${other}\``);
	add(`${name}-type`, 'case', `<input type="${cap}" bind:${name}={v} />`, `\`bind:${name}\` with the type \`${cap}\``);
	add(`${name}-type`, 'empty', `<input type="" bind:${name}={v} />`, `\`bind:${name}\` with an empty \`type\` attribute`);
	add(`${name}-type`, 'space', `<input type="${want} " bind:${name}={v} />`, `\`bind:${name}\` with a space after the type`);
	add(
		`${name}-type`,
		'accepted',
		`<input type="${want}" bind:${name}={v} />\n<input bind:${name}={v} type=${want} />\n<input {...o} type='${want}' bind:${name}={v} />\n<input type="${want.replace('e', '&#101;')}" bind:${name}={v} />`,
		`\`bind:${name}\` with the type \`${want}\`, quoted, unquoted, after the binding, after a spread attribute, and with a character reference`
	);
}

// ---- bind.target.select-multiple ---------------------------------------------------------------
add('select-multiple', 'expression', '<select multiple={true} bind:value={v}></select>', 'a `multiple` attribute with an expression value');
add('select-multiple', 'shorthand', '<select bind:focused={v} {multiple}></select>', 'a shorthand `multiple` attribute, with `bind:focused`');
add('select-multiple', 'mixed', '<select multiple="{v}a" bind:clientWidth={v}></select>', 'a `multiple` attribute with an expression tag and text');
add('select-multiple', 'before-contenteditable', '<select multiple="{v}" bind:innerText={v}></select>', 'a dynamic `multiple` attribute, with `bind:innerText` and no `contenteditable` attribute');
add(
	'select-multiple',
	'accepted',
	'<select multiple bind:value={v}></select>\n<select multiple="false" bind:value={v}></select>\n<select multiple="" bind:focused={v}></select>\n<select multiple={v} bind:this={v}></select>\n<input type="file" multiple={v} bind:files={v} />',
	'valueless and static `multiple` attributes, and dynamic ones with `bind:this` and on an `input`'
);

// ---- bind.target.svg-offset-width --------------------------------------------------------------
add('svg-offset-width', 'inside', '<svg><foreignObject bind:offsetWidth={v} /></svg>', 'an element with an SVG element name in upper and lower case inside `svg`');
add('svg-offset-width', 'svg', '<svg bind:offsetWidth={v}></svg>', 'the `svg` element');
add('svg-offset-width', 'font', '<font bind:offsetWidth={v}>a</font>', '`font` outside `svg`');
add('svg-offset-width', 'unknown', '<div><unknown bind:offsetWidth={v}></unknown></div>', '`unknown` outside `svg`');
add(
	'svg-offset-width',
	'accepted',
	'<svg><a href="/" bind:offsetWidth={v}>a</a><title bind:offsetWidth={v}>a</title><foreignobject bind:offsetWidth={v} /></svg>\n<svg bind:offsetHeight={v} bind:clientWidth={v} bind:clientHeight={v} bind:contentRect={v}><rect bind:offsetHeight={v} /></svg>',
	'elements in `svg` whose names are not SVG element names, compared case-sensitively, and other dimension bindings on SVG elements'
);

// ---- bind.target.contenteditable ---------------------------------------------------------------
add('contenteditable', 'missing', '<div bind:innerHTML={v}></div>', '`bind:innerHTML` without a `contenteditable` attribute');
add('contenteditable', 'missing-body', '<svelte:body bind:innerText={v} />', '`bind:innerText` on `svelte:body`');
add('contenteditable', 'spread', "<div {...{ contenteditable: 'true' }} bind:textContent={v}></div>", 'a `contenteditable` property of a spread attribute');
add('contenteditable', 'shorthand', '<div bind:textContent={v} {contenteditable}></div>', 'a shorthand `contenteditable` attribute');
add('contenteditable', 'quoted', '<svelte:element this="p" contenteditable="{true}" bind:innerText={v} />', 'a `contenteditable` attribute with a quoted expression tag, on `svelte:element`');
add(
	'contenteditable',
	'accepted',
	'<div contenteditable bind:innerHTML={v}></div>\n<div contenteditable="false" bind:innerText={v}></div>\n<div bind:textContent={v} contenteditable=""></div>\n<svelte:element this="p" contenteditable="plaintext-only" bind:innerHTML={v} />\n<input type="text" contenteditable="true" bind:innerHTML={v} />\n<select multiple contenteditable="true" bind:innerHTML={v}></select>',
	'valueless and static `contenteditable` attributes'
);

// ---- bind.target.attribute-names ---------------------------------------------------------------
add('attribute-names', 'type', '<input TYPE="checkbox" bind:checked={v} />', 'an attribute named `TYPE`');
add('attribute-names', 'type-spread', "<input {...{ type: 'file' }} bind:files={v} />", 'a `type` property of a spread attribute');
add('attribute-names', 'type-directive', '<input data-type="checkbox" Type={v} class:type={v} bind:checked={v} />', 'an attribute named `Type` with a dynamic value, and other items whose names contain `type`');
add('attribute-names', 'contenteditable', '<div CONTENTEDITABLE="true" bind:innerHTML={v}></div>', 'an attribute named `CONTENTEDITABLE`');
add(
	'attribute-names',
	'accepted',
	'<select MULTIPLE={v} bind:value={v}></select>\n<select multiple Multiple={v} {...{ multiple: v }} bind:value={v}></select>\n<input TYPE bind:value={v} />\n<input Type={v} type="checkbox" bind:checked={v} />\n<input {...{ type: v }} bind:focused={v} />\n<div ContentEditable={v} contenteditable bind:innerHTML={v}></div>',
	'dynamic and valueless attributes whose names differ in case from `type`, `multiple` and `contenteditable`, and spread attributes, next to the attributes themselves and alone'
);

// ---- the whole table and the SVG element names, as the specification lists them ------------------

/** @param {string} file @returns {string} */
const spec = (file) => fs.readFileSync(path.join(ROOT, 'spec', file), 'utf8');
/** @param {string} text @returns {string[]} the code spans of a text */
const ticks = (text) => [...text.matchAll(/`([^`]+)`/g)].map((m) => m[1]);

/** The rows of sec-bind-targets-table: the names, and the elements they are valid on (or `null`).
 * @type {{ names: string[], on: string[] | null, but: string[] }[]} */
const rows = spec('11-bindings/02-binding-targets.md')
	.split('\n')
	.filter((l) => /^\| `/.test(l))
	.map((l) => {
		const [, names, valid] = l.split('|');
		const any = valid.trim().startsWith('any');
		return { names: ticks(names), on: any ? null : ticks(valid.replace(/\(.*?\)/g, '')), but: any ? ticks(valid) : [] };
	});
if (rows.flatMap((r) => r.names).length !== 47) throw new Error('the table of the bindings has changed');

/** The start tag of an element on which `bind:<name>` breaks no other rule.
 * @param {string} el @param {string} name */
const tag = (el, name) => {
	const attrs =
		(el === 'input' && name === 'checked' ? ' type="checkbox"' : '') +
		(el === 'input' && name === 'files' ? ' type="file"' : '') +
		(['innerHTML', 'innerText', 'textContent'].includes(name) ? ' contenteditable' : '');
	return el.startsWith('svelte:') || ['input', 'img'].includes(el) ? `<${el}${attrs} bind:${name}={v} />` : `<${el}${attrs} bind:${name}={v}></${el}>`;
};
for (const { names, on, but } of rows) {
	for (const name of names) {
		if (on) {
			for (const el of on) add('valid-elements', `accepted-${name}-${el.replace(':', '-')}`, tag(el, name), `\`bind:${name}\` on \`${el}\``);
			add('valid-elements', `rejected-${name}`, tag('div', name), `\`bind:${name}\` on \`div\``);
		} else {
			// a `contenteditable` attribute is illegal on `svelte:body` (svelte-body.attributes)
			const other = tag('div', name).includes('contenteditable') ? 'my-element' : 'svelte:body';
			add('general', `accepted-${name}`, tag('div', name) + '\n' + tag(other, name), `\`bind:${name}\` on \`div\` and \`${other}\``);
			for (const el of but) add('invalid-elements', `${name}-${el.replace(':', '-')}`, `<${el} bind:${name}={v} />`, `\`bind:${name}\` on \`${el}\``);
		}
	}
}

const svgNames = ticks(/^The \*\*SVG element names\*\* are (.*)$/m.exec(spec('02-markup/11-namespaces.md'))?.[1] ?? '');
if (svgNames.length < 80) throw new Error('the list of the SVG element names was not found');
for (const n of svgNames) add('svg-offset-width', `name-${n}`, `<div><${n} bind:offsetWidth={v}></${n}></div>`, `\`bind:offsetWidth\` on \`${n}\``);

// ---- bind.target.component ---------------------------------------------------------------------
const NAMES = ['value', 'checked', 'group', 'files', 'innerHTML', 'innerWidth', 'offsetWidth', 'this', 'clientwidth', 'anything', 'value:x', 'toString'].map((n) => `bind:${n}={v}`).join(' ');
add('component', 'accepted', `<Child ${NAMES} />\n{#if v}<Child type={v} multiple={v} contenteditable={v} ${NAMES} />{/if}`, 'names of the table and other names, on a component element');
add('component', 'accepted-legacy', `<svelte:component this={Child} type ${NAMES} />\n{#if v}<svelte:self ${NAMES} />{/if}`, 'names of the table and other names, on `svelte:component` and `svelte:self` in legacy mode', { runes: false });

// ---- the model ---------------------------------------------------------------------------------

const FILENAME = 'main.svelte';
const convs = cases.map((c) => convert(c.source, c.options));
const items = cases.map((c, k) => {
	const item = astItem(c.source, { fragments: convs[k].syntax.fragments });
	return { ...item, declarations: declarations(c.source, item) };
});
const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
const inputs = cases.map((c, k) => {
	const ast = asts[k];
	if (!ast.ok) throw new Error(`${c.name}: the model does not parse the source text: ${JSON.stringify(ast)}`);
	return codesInput({ ...convs[k], component: ast.component }, c.source, c.options, { filename: FILENAME, warnings: [] });
});
const outs = run('check-codes', inputs);
/** @param {any} r @returns {string[]} */
const errorCodes = (r) => [...new Set(r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code))].sort();

// ---- the tests ---------------------------------------------------------------------------------

const CHILD = `<script>\n\tlet props = $props();\n</script>\n\n<p>{Object.keys(props).length}</p>\n`;

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	const errors = errorCodes(r);
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const code = errors[0];
	if (c.name.includes('--accepted') === !!code) throw new Error(`${c.name}: ${code ?? 'no error'}`);
	stats[code ?? 'compile'] = (stats[code ?? 'compile'] ?? 0) + 1;
	const lines = [`\tspec: ${JSON.stringify([c.req])}`, `\tdescription: ${JSON.stringify(`${c.what.replace(/^[a-z]/, (x) => x.toUpperCase())} (generated from the Lean model)`)}`, `\tkind: '${code ? 'compile-error' : 'compile'}'`];
	lines.push(`\tcompileOptions: ${JSON.stringify(c.options)}`);
	if (code) lines.push(`\terror: { code: '${code}' }`);
	files.set(`${c.name}/main.svelte`, c.source);
	if (c.source.includes('./Child.svelte')) files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/11-bindings-03.js from the Lean model of the compile codes\n` +
			`// (formal/lean/SvelteStatic/Pkg11Bindings03.lean, Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n${lines.join(',\n')}\n});\n`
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
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: cases.length, ...stats }, null, 1));
}
