#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-17-styling-03) for the early errors of style
 * sheets (sec-style-early-errors-list) from the Lean model (`svelte-model css-errors`,
 * formal/lean/SvelteStyle/Pkg17Styling03Command.lean). The command reads the content of the `style`
 * element from its text and runs `sheetErrors` and `SvelteStatic.Css.sheetDiags`, the definitions that
 * the theorems of formal/lean/SvelteStyle/Pkg17Styling03*.lean are about.
 *
 * For each requirement, `reject` lists style sheets with one early error, each for a different part of
 * the condition (a position in the sheet, in the selector list, in pseudo-class arguments), and
 * `accept` lists near misses, which one test compiles together. The model gives the codes; the script
 * fails if it does not reject a sheet of `reject` with the code of the requirement alone, if it rejects
 * a sheet of `accept`, or if the two definitions differ.
 *
 * Not generated, because the reference is known to be wrong there (sec-annex-f-css-global-order): a
 * list in which a complex selector without a bare `:global` comes before the first one with it
 * (`.y, .x :global {}`).
 *
 *   node tools/lean-packages/17-styling-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-17-styling-03');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {{ req: string, code: string, reject: Record<string, string>, accept: string[] }[]} */
const FAMILIES = [
	{
		req: 'css.global-block.modifier-start',
		code: 'css_global_block_invalid_modifier_start',
		reject: {
			alone: ':global.x { }',
			'second-selector-in-at-rule': '@media print { :global .y, :global:hover .x { } }'
		},
		accept: ['p { :global.x { } }', 'p { @media print { :global.x { } } }', 'p :global.x { }']
	},
	{
		req: 'css.global-block.modifier',
		code: 'css_global_block_invalid_modifier',
		reject: {
			alone: '.x:global { }',
			repeated: '.x:global:global { }',
			'later-relative': 'p :global .x:global { }',
			nested: 'p { .x:global .y { } }'
		},
		accept: ['p :global:global { }', '.x :global.y:global { }']
	},
	{
		req: 'css.global-block.combinator',
		code: 'css_global_block_invalid_combinator',
		reject: {
			child: '.x > :global { }',
			'next-nested-leading': 'p { + :global .y { } }',
			'subsequent-after-global': '.x :global ~ :global { }',
			'column-compound': '.x || :global.y { }'
		},
		accept: ['p :global > .x { }', 'p > :global(.x) { }']
	},
	{
		req: 'css.global-block.list',
		code: 'css_global_block_invalid_list',
		reject: {
			first: ':global, :global .x { }',
			'middle-nested': 'p { .x :global, :global, .y :global { } }'
		},
		accept: [':global .x, :global .y { }', 'p { :global(.x), .y { } }']
	},
	{
		req: 'css.global-block.list-mixed',
		code: 'css_global_block_invalid_list',
		reject: {
			second: '.x :global, .y { }',
			'third-nested': 'p { .x :global, .z :global .w, .y { } }',
			'function-does-not-count': 'p :global .x, :global(.y) { }'
		},
		accept: ['.x :global, .y :global .z { }', 'p { :global.x, .y :global { } }']
	},
	{
		req: 'css.global-block.declaration',
		code: 'css_global_block_invalid_declaration',
		reject: {
			alone: ':global { color: red }',
			'nested-after-rule': 'p { :global { q { } color: red; } }',
			'custom-property-in-at-rule': '@media print { :global { --x: ; } }'
		},
		accept: [
			'.x :global { color: red }',
			':global .x { color: red }',
			':global { q { color: red } @media print { color: red } }'
		]
	},
	{
		req: 'css.global-block.nested-modifier-start',
		code: 'css_global_block_invalid_modifier_start',
		reject: {
			alone: ':global { &.x { } }',
			'in-at-rule-and-arguments': ':global { @media print { p:is(.a &) { } } }'
		},
		accept: [
			'div :global { &.x { } }',
			'div { :global { &.x { } } }',
			':global { p { & .x { } } }',
			':global .a { & .x { } }',
			':global(.a) { &.x { } }'
		]
	},
	{
		req: 'css.global-block.placement',
		code: 'css_global_block_invalid_placement',
		reject: {
			is: 'p:is(:global) { }',
			'has-not-first': 'p:has(a :global) { }',
			'second-argument-deep': 'p { q:not(.x:where(.z, :global.y)) { } }'
		},
		accept: ['p:is(:global(.a)) { }', 'p:is(:global(.a) :global) { }', 'p:is(.x:global) { }', 'p::slotted(:global) { }']
	},
	{
		req: 'css.global.placement',
		code: 'css_global_invalid_placement',
		reject: {
			middle: '.a :global(.b) .c { }',
			'in-arguments-with-pseudo': 'p:is(.a :global(.b):hover .c) { }',
			'after-a-sequence': 'p { .a > :global(.b) :global(.c) > .d { } }'
		},
		accept: [
			'.a :global(.b) :global(.c) { }',
			':global(.a) .b { }',
			':global(.a) .b :global(.c) .d { }',
			'.a :global(.b).x .c { }'
		]
	},
	{
		req: 'css.global.selector-list',
		code: 'css_global_invalid_selector_list',
		reject: {
			type: '.foo:global(div) { }',
			'universal-in-arguments': 'p:is(.foo:global(*)) { }',
			'type-with-more': 'p { .foo:hover:global(svg|a.x > b) { } }'
		},
		accept: ['.foo:global(.x div) { }', ':global(div).foo { }', '.foo :global(div) { }']
	},
	{
		req: 'css.global.type-after',
		code: 'css_type_selector_invalid_placement',
		reject: {
			type: ':global(.a)p { }',
			universal: 'q :global(.a)* { }',
			'after-bare': 'p :global* { }',
			'in-arguments': 'p { q:is(.x:global(.a)p) { } }'
		},
		accept: [':global(.a) p { }', ':global(.a):is(p) { }', ':global(.a).x { }']
	},
	{
		req: 'css.global.selector',
		code: 'css_global_invalid_selector',
		reject: {
			'relative-before': 'div :global(a, b) { }',
			'simple-after': ':global(a, b):hover { }',
			'in-arguments': 'p { q:not(:global(a, b) c) { } }'
		},
		accept: [':global(a, b) { }', 'p:is(:global(a, b)) { }', '.x, :global(a, b), .y { }', ':global(a:is(b, c)) .x { }']
	},
	{
		req: 'css.nesting.placement',
		code: 'css_nesting_selector_invalid_placement',
		reject: {
			alone: '& { }',
			'arguments-in-at-rule': '@media print { p:is(.x &) { } }',
			'second-in-the-function': ':global(& &) { }',
			'second-argument': ':global(.x, &) { }',
			'after-the-function': ':global(&) & { }',
			'function-in-a-list': ':global(&), .x { }',
			'function-not-first': '.x :global(&) { }',
			'function-in-a-compound': ':global(&):hover { }'
		},
		accept: [
			':global(&) { }',
			':global(&.x) div { }',
			':global(&, .x) { }',
			'p { & { } .x & { } q:is(&) { } }',
			'div { @media screen { & { } } }',
			'p::slotted(&) { }'
		]
	},
	{
		req: 'css.selector.leading-combinator',
		code: 'css_selector_invalid',
		reject: {
			child: '> p { }',
			'second-selector': 'p, + q { }',
			'in-at-rule': '@media print { ~ p { } }',
			'in-keyframes': '@keyframes k { || from { } }'
		},
		accept: ['p { > q { } @media print { + q { } } }', 'p:has(> q, + q) { }', 'p::slotted(> q) { }']
	}
];

/** @type {{ name: string, req: string, code: string | null, content: string }[]} */
const cases = [];
for (const f of FAMILIES) {
	const family = f.req.replace(/^css\./, '').replaceAll('.', '-');
	for (const [name, content] of Object.entries(f.reject)) cases.push({ name: `${family}-${name}`, req: f.req, code: f.code, content });
	cases.push({ name: `${family}-ok`, req: f.req, code: null, content: `\n\t${f.accept.join('\n\t')}\n` });
}

/** @type {{ syntaxError: string | null, errors: string[], static: string[], distinct: boolean }[]} */
const results = JSON.parse(execFileSync(BIN, ['css-errors'], { input: JSON.stringify(cases.map((c) => c.content)), encoding: 'utf8' }));

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = results[k];
	const expected = JSON.stringify(c.code ? [c.code] : []);
	if (r.syntaxError !== null || JSON.stringify(r.errors) !== expected || JSON.stringify(r.static) !== expected || !r.distinct)
		throw new Error(`${c.name}: the model says ${JSON.stringify(r)} for ${c.content}`);
	files.set(`${c.name}/main.svelte`, `<p>x</p>\n\n<style>${c.code ? `\n\t${c.content}\n` : c.content}</style>\n`);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/17-styling-03.js from the Lean model of the early errors of
// style sheets (formal/lean/SvelteStyle/Pkg17Styling03*.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify([c.req])},
	description: ${JSON.stringify(c.code ? `The style sheet ${c.content} is rejected with ${c.code}` : `Near misses of ${c.req} have no early error`)},
	kind: ${c.code ? `'compile-error',\n\terror: { code: ${JSON.stringify(c.code)} }` : "'compile'"}
});
`
	);
});

if (check) {
	/** @type {string[]} */
	const problems = [];
	const found = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
	for (const [name, text] of files) {
		if (!found.includes(name)) problems.push(`missing: ${name}`);
		else if (fs.readFileSync(path.join(OUT, name), 'utf8') !== text) problems.push(`different: ${name}`);
	}
	for (const name of found) if (!files.has(name)) problems.push(`extra: ${name}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${cases.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [name, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, name)), { recursive: true });
		fs.writeFileSync(path.join(OUT, name), text);
	}
	console.log(`wrote ${cases.length} tests`);
}
