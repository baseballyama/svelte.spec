#!/usr/bin/env node
/**
 * Work package 01-source-text-10: the values of the `customElement` attribute of `<svelte:options>`
 * (sec-svelte-options-custom-element).
 *
 * Runs `svelte-model pkg-01-source-text-09` (formal/lean/SvelteElements/Pkg01SourceText09Command.lean), whose
 * `diagnostics` the theorems of formal/lean/SvelteElements/Pkg01SourceText10Reqs.lean are about (Annex D), and
 * writes tests/suite/90-formal-pkg-01-source-text-10. The model decides whether each source text is accepted,
 * the code of the error, and the warnings.
 *
 *   node tools/lean-packages/01-source-text-10.js            write the tests
 *   node tools/lean-packages/01-source-text-10.js --check    compare them with the files (exit code 1 on a difference)
 *
 * SVELTE_MODEL_BIN selects another `svelte-model` executable.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput, codesExtras } from '../lean-check/codes.js';
import { rendererOption } from '../lean-check/a11y.js';
import { extInput } from '../lean-check/es.js';
import { sideTable, declarations } from '../lean-check/unified.js';
import { rekey, run } from '../lean-check/unified-run.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-01-source-text-10';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const FILENAME = 'main.svelte';

/**
 * `reference`: the test is about which of two errors is reported, or about a property written twice.
 * @typedef {{ name: string, spec: string, source: string, options: any, reference?: boolean }} Case
 */
/** @type {Case[]} */
const cases = [];

/**
 * One case for each `[name, attribute, script?]`, in `<svelte:options attribute />`. The name of the test is the
 * last part of the requirement id and `name`.
 * @param {string} spec @param {Array<[string, string, string?]>} list @param {{ options?: any, reference?: boolean }} [more]
 */
const add = (spec, list, { options = { customElement: true }, reference } = {}) => {
	for (const [name, attribute, script] of list)
		cases.push({
			name: `${spec}-${name}`,
			spec: `options.ce.${spec}`,
			source: `<svelte:options ${attribute} />\n\n${script ? `<script>\n\t${script}\n</script>\n\n` : ''}<p>x</p>\n`,
			options,
			reference
		});
};
const ce = (/** @type {string} */ value) => `customElement={${value}}`;
const text = (/** @type {string} */ value) => `customElement="${value}"`;

add('boolean', [['none', 'customElement']]);

add('non-object', [
	['string', ce("'x-a'")],
	['quoted-string', text("{'x-a'}")],
	['template', ce('`x-a`')],
	['shorthand', '{customElement}'],
	['undefined', ce('undefined')],
	['array', ce('[]')],
	['function', ce('() => ({})')],
	// ReadCustomElementOption looks at the first part of the value
	['expression-text', text('{b}-a')]
]);

add('object-shape', [
	['spread', ce("{ tag: 'x-a', ...o }")],
	['computed', ce("{ [k]: 'x-a' }")],
	['computed-string', ce("{ ['tag']: 'x-a' }")],
	['string-key', ce("{ 'tag': 'x-a' }")],
	['number-key', ce("{ tag: 'x-a', 0: 1 }")]
]);

{
	// whether the component is a custom element component shows in the placement of `$host`
	const host = '$host();';
	add('null', [
		['plain', ce('null')],
		['parentheses', ce('((null))')],
		['host', ce('null'), host]
	], { options: {} });
	add('null', [['host-option', ce('null'), host]]);
	add('empty-tag', [
		['text', text('')],
		['object', ce("{ tag: '', shadow: 'none' }")],
		['host', text(''), host]
	], { options: {} });
}

const names = [0x61, 0x7a, 0x30, 0x39, 0x5f, 0x2e, 0xb7, 0xc0, 0xd6, 0xd8, 0xf6, 0xf8, 0x37d, 0x37f, 0x1fff, 0x200c, 0x200d, 0x203f, 0x2040, 0x2070, 0x218f, 0x2c00, 0x2fef, 0x3001, 0xd7ff, 0xf900, 0xfdcf, 0xfdf0, 0xfffd, 0x10000, 0xeffff];
const hex = (/** @type {number} */ n) => n.toString(16);
add('tagname', [
	// the first and the last code point of every range of TagNameRegExp, before and after the hyphen
	['ranges', text(`a${String.fromCodePoint(...names)}-${String.fromCodePoint(...names)}`)],
	['hyphens', text('a--')],
	['no-hyphen', text('xa')],
	['upper-first', text('X-a')],
	['upper-later', text('x-aB')],
	['digit-first', text('1-a')],
	['hyphen-first', text('-a')],
	['non-ascii-first', text('\u00e9-a')],
	// code points next to the ranges
	...[0x2f, 0xd7, 0xf7, 0x37e, 0x200b, 0x2190, 0x3000, 0xfdd0, 0xf0000].map((n) => /** @type {[string, string]} */ ([`code-${hex(n)}`, text(`a-${String.fromCodePoint(n)}`)])),
	['property', ce("{ tag: 'xa' }")],
	['number', ce('{ tag: 1 }')],
	['null', ce('{ tag: null }')],
	['template', ce('{ tag: `x-a` }')],
	['shorthand', ce('{ tag }')],
	['method', ce('{ tag() {} }')],
	['parentheses', ce("{ tag: ('x-a') }")]
]);
add('tagname', [
	['first-valid', ce("{ tag: 'x-a', tag: 1 }")],
	['first-invalid', ce("{ tag: 1, tag: 'x-a' }")]
], { reference: true });

add('tagname-text-with-expression', [
	['identifier', text('a-{b}')],
	['literal', text("x-{'a'}")],
	['after-reserved', text('font-face{b}')]
]);

add('reserved', [
	...['annotation-xml', 'color-profile', 'font-face', 'font-face-src'].map((n) => /** @type {[string, string]} */ ([n, text(n)])),
	...['font-face-uri', 'font-face-format', 'font-face-name', 'missing-glyph'].map((n) => /** @type {[string, string]} */ ([n, ce(`{ tag: '${n}' }`)])),
	['longer', text('font-face-x')]
]);

add('props', [
	['valid', ce("{ props: { a: { type: 'String' }, b: { type: 'Number', reflect: true }, c: { type: 'Boolean', reflect: false, attribute: 'c-c' }, d: { type: 'Array' }, e: { type: 'Object' }, f: {} } }")],
	['parentheses', ce("{ props: ({ a: ({ reflect: (true) }) }) }")],
	['identifier', ce('{ props: p }')],
	['array', ce("{ props: ['a'] }")],
	['spread', ce('{ props: { ...p } }')],
	['computed', ce('{ props: { [k]: {} } }')],
	['string-key', ce("{ props: { 'a': {} } }")],
	['entry', ce("{ props: { a: {}, b: 'String' } }")],
	['inner-spread', ce('{ props: { a: { ...p } } }')],
	['inner-computed', ce("{ props: { a: { ['type']: 'String' } } }")],
	['inner-string-key', ce("{ props: { a: { 'type': 'String' } } }")],
	['type-name', ce("{ props: { a: { type: 'Function' } } }")],
	['type-constructor', ce('{ props: { a: { type: String } } }')],
	['type-number', ce('{ props: { a: { type: 1 } } }')],
	['reflect', ce("{ props: { a: { reflect: 'true' } } }")],
	['reflect-operator', ce('{ props: { a: { reflect: !0 } } }')],
	['attribute', ce('{ props: { a: { attribute: false } } }')],
	['unknown', ce("{ props: { a: { attribute: 'a', default: 1 } } }")]
]);

add('shadow', [
	['open', ce("{ shadow: 'open' }")],
	['none', ce("{ shadow: 'none' }")],
	['object', ce("{ shadow: { mode: m, ...o } }")],
	['closed', ce("{ shadow: 'closed' }")],
	['boolean', ce('{ shadow: true }')],
	['shorthand', ce('{ shadow }')],
	['template', ce('{ shadow: `open` }')]
]);

add('valid-object', [
	['empty', ce('{}')],
	['all', ce("({ tag: 'x-a', props: { a: { type: 'Number' } }, shadow: 'none', extend: (c) => class extends c {} })")],
	['extend', ce('{ extend: 1 }')],
	['other', ce("{ Tag: 1, tagName: 2, get x() { return 1; }, y() {} }")]
]);

// other ways to write the same values: quotes, character references, escapes, comments
add('empty-tag', [
	['single-quotes', "customElement=''"],
	['all', ce("{ tag: '', props: {}, shadow: {}, extend: null }")]
]);
add('null', [
	['quoted', text('{null}')],
	['comment', ce('/* a */ null')],
	['then-text', text('{null}-a')]
]);
add('non-object', [
	['number', ce('0')],
	['regexp', ce('/null/')],
	['sequence', ce('(0, null)')],
	['void', ce('void 0')]
]);
add('object-shape', [['computed-other', ce('{ [`x`]: 1, extend: 1 }')]]);
add('tagname', [
	['unquoted', 'customElement=xa'],
	['unquoted-valid', 'customElement=x-a'],
	['reference', text('x&#45;a')],
	['reference-invalid', text('x-&nbsp;a')],
	['space', text('x-a ')],
	['new-line', text('x-a\n')],
	['escape', ce("{ tag: 'x\\u002da' }")],
	['escape-invalid', ce("{ tag: 'x-\\x41' }")],
	['escaped-key', ce("{ t\\u0061g: 'xa' }")],
	['getter', ce("{ get tag() { return 'x-a'; } }")],
	['regexp', ce('{ tag: /x-a/ }')],
	['concatenation', ce("{ tag: 'x-' + 'a' }")]
]);
add('tagname-text-with-expression', [['unquoted', 'customElement=a-{b}'], ['null', text('a-{null}')], ['space', text(' {null}')]]);
add('reserved', [['reference', text('font&#45;face')], ['escape', ce("{ tag: '\\x66ont-face' }")]]);
add('props', [
	['null', ce('{ props: null }')],
	['shorthand', ce('{ props }')],
	['method', ce('{ props() {} }')],
	['entry-shorthand', ce('{ props: { a } }')],
	['entry-method', ce('{ props: { a() {} } }')],
	['entry-second', ce("{ props: { a: { type: 'String' }, b: { type: 'x' } } }")],
	['type-lower', ce("{ props: { a: { type: 'string' } } }")],
	['type-null', ce('{ props: { a: { type: null } } }')],
	['type-shorthand', ce('{ props: { a: { type } } }')],
	['reflect-null', ce('{ props: { a: { reflect: null } } }')],
	['attribute-null', ce('{ props: { a: { attribute: null } } }')],
	['attribute-empty', ce("{ props: { a: { attribute: '' } } }")],
	['attribute-template', ce('{ props: { a: { attribute: `a` } } }')]
]);
add('shadow', [
	['null', ce('{ shadow: null }')],
	['empty', ce("{ shadow: '' }")],
	['upper', ce("{ shadow: 'OPEN' }")],
	['array', ce('{ shadow: [] }')],
	['method', ce('{ shadow() {} }')],
	['escape', ce("{ shadow: '\\x6fpen' }")]
]);
add('valid-object', [
	['comments', ce("{ /* a */ tag: /* b */ 'x-a' /* c */ }")],
	['nested', ce('{ x: { ...y, [z]: 1 }, extend: { ...y } }')]
]);

// a TypeScript assertion is neither a literal nor an object literal
for (const [spec, name, value] of [
	['non-object', 'assertion-null', 'null as any'],
	['non-object', 'assertion-object', '{} satisfies X'],
	['tagname', 'assertion', "{ tag: 'x-a' as string }"],
	['props', 'assertion', '{ props: { a: {} as X } }'],
	['props', 'assertion-type', "{ props: { a: { type: 'String' as const } } }"],
	['shadow', 'assertion', '{ shadow: {} as X }'],
	['valid-object', 'extend-types', "{ tag: 'x-a', extend: (c: any) => c as X }"]
])
	cases.push({ name: `${spec}-${name}`, spec: `options.ce.${spec}`, source: `<script lang="ts"></script>\n\n<svelte:options ${ce(value)} />\n\n<p>x</p>\n`, options: { customElement: true } });

// the order of the steps: keys, tag, props, shadow
add('tagname', [['before-props', ce("{ shadow: 1, props: 1, tag: 1 }")]], { reference: true });
add('props', [['before-shadow', ce("{ shadow: 1, props: 1, tag: 'x-a' }")]], { reference: true });
add('object-shape', [['before-tag', ce('{ tag: 1, ...o }')]], { reference: true });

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
		return { syntax: { externals: [], fragments: [] }, static: { bound: [], sites: [] }, options: { runes: null, customElement: !!c.options.customElement, experimentalAsync: false } };
	}
}
const convs = cases.map(facts);

/**
 * The shapes of the expression of a TypeScript component whose `<svelte:options>` the reference parser rejects,
 * read from a source text of the same length that has the expression at the same position in a render tag.
 * (`codesInput` parses these expressions as JavaScript.)
 * @param {string} source
 */
function typescriptShapes(source) {
	if (!source.startsWith('<script lang="ts">')) return [];
	const text = source.replace(/<svelte:options customElement=\{(.*)\} \/>/, (_, e) => `{@render${' '.repeat(21)}f(${e})}  `);
	if (text.length !== source.length) throw new Error(`no expression in ${source}`);
	const { shapes } = codesExtras(text, { filename: FILENAME });
	if (!shapes.length) throw new Error(`no shapes for ${source}`);
	return shapes.map((/** @type {any} */ s) => ({ ...s, shapeOverridden: true }));
}
const items = cases.map((c, k) => {
	const it = astItem(c.source, { fragments: convs[k].syntax.fragments });
	return { ...it, declarations: declarations(c.source, it) };
});
const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
const inputs = cases.map((c, k) => {
	if (!asts[k].ok) throw new Error(`${c.name}: the model does not parse the source text: ${JSON.stringify(asts[k])}`);
	const component = asts[k].component;
	const keyed = rekey(component, convs[k].syntax, convs[k].static);
	const shapes = typescriptShapes(c.source);
	const at = (/** @type {any} */ f) => `${f.kind}:${f.span.start}:${f.span.stop}`;
	const own = new Set(shapes.map(at));
	keyed.syntax = { ...keyed.syntax, fragments: [...keyed.syntax.fragments.filter((/** @type {any} */ f) => !own.has(at(f))), ...shapes] };
	const input = codesInput({ ...convs[k], component, ...keyed }, c.source, c.options, { filename: FILENAME, warnings: [] });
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
	if (errors.length > 1) throw new Error(`${c.name}: more than one error: ${errors}`);
	const lines = [`\tspec: ${q([c.spec])}`, `\tdescription: ${q(/** @type {string} */ (/<svelte:options .*\/>/s.exec(c.source)?.[0]))}`];
	if (c.reference) lines.push(`\tlevel: 'reference'`);
	const opts = Object.keys(c.options).length ? [`\tcompileOptions: ${q(c.options)}`] : [];
	if (errors.length) lines.push(`\tkind: 'compile-error'`, ...opts, `\terror: { code: ${q(errors[0])} }`);
	else lines.push(`\tkind: '${warnings.length ? 'compile-warning' : 'compile'}'`, ...opts, `\twarnings: ${q(warnings)}`);
	table.push(`${c.name}: ${errors[0] ?? 'accepted'} ${warnings}`);
	files.set(`${c.name}/${FILENAME}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/01-source-text-10.js from the Lean model of <svelte:options>\n` +
			`// (formal/lean/SvelteElements/Pkg01SourceText10Reqs.lean, Annex D). Do not edit: regenerate.\n` +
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
