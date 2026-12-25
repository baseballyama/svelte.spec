#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-09-control-flow-03) for the texts that are
 * an if, each, key or await block, from the Lean model of the syntax
 * (formal/lean/SvelteSyntax/Pkg09ControlFlow03*.lean, `svelte-model ast-blocks`):
 *
 * - *-forms: the forms of a block that its production matches, together in one component
 *   (`IfText`, `EachText`, `KeyText`, `AwaitText`), each of them accepted;
 * - places, places-omitted-end-tags: the four blocks in every kind of construct (`Inside`), where
 *   the source text is accepted because the rest completes the constructs (`Accepts.whole`);
 * - the others: a text that starts a block and is not one is rejected, also inside other
 *   constructs.
 *
 *   node tools/lean-packages/09-control-flow-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a generated file would change. The model
 * binary is formal/lean/.lake/build/bin/svelte-model, or SVELTE_MODEL_BIN. The answers of the
 * external nonterminals come from the JavaScript oracle (tools/lean-syntax/front.js).
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-09-control-flow-03');
const check = process.argv.includes('--check');

const IF = ['if.syntax'];
const EACH = ['each.syntax'];
const KEY = ['key.syntax'];
const AWAIT = ['await.syntax'];
const ALL = [...IF, ...EACH, ...KEY, ...AWAIT];

/** @type {[name: string, spec: string[], description: string, accepted: boolean, source: string][]} */
const CASES = [
	['if-forms', IF, 'if blocks with every combination of clauses, empty fragments and white space in every tag', true, [
		'{#if a}{/if}',
		'{ #if  a }b{ /if }',
		'{#if a}b{:else}c{/if}',
		'{#if a}b{:else if c}d{/if}',
		'{#if a}b{:else if c}{:else if d}e{:else}f{/if}',
		'{\n#if\n(a)\n}b{\n:else\n\tif\nc\n}d{ :else }e{\n/if\n}',
		'{#if /* { */ a}{#if b}c{:else}d{/if}{:else}e{/if}'
	].join('\n')],
	['each-forms', EACH, 'each blocks with every combination of context, index, key and else clause', true, [
		'{#each a}{/each}',
		'{#each a as b}{b}{/each}',
		'{#each a, i}{i}{/each}',
		'{#each a, b as c}{c}{/each}',
		'{#each a as b, i}{b}{i}{/each}',
		'{#each a as b (b)}{b}{/each}',
		'{#each a as b, i (b)}{b}{i}{/each}',
		'{#each a as b,i(b)}{b}{i}{/each}',
		'{#each a as { c, d = 1, ...e } , i ( c ) }{c}{:else}f{/each}',
		'{#each\na\nas\n[b, c]\n}{b}{ :else }d{ /each }'
	].join('\n')],
	['key-forms', KEY, 'key blocks with white space in the tags, an empty fragment and a nested key block', true, [
		'{#key a}{/key}',
		'{ #key\n{ a }.a }b{ /key }',
		'{#key a}{#key b}c{/key}{/key}'
	].join('\n')],
	['await-forms', AWAIT, 'await blocks with the clauses in both orders, in the opening tag, and with and without values', true, [
		'{#await a}{/await}',
		'{#await a}b{:then}c{/await}',
		'{#await a}b{:then c}{c}{/await}',
		'{#await a}b{:catch}c{/await}',
		'{#await a}b{:then c}{c}{:catch d}{d}{/await}',
		'{#await a}b{:catch d}{d}{:then c}{c}{/await}',
		'{#await a then}b{/await}',
		'{#await a then }b{:catch d}{d}{/await}',
		'{#await a then b}{b}{:catch}c{/await}',
		'{#await a catch}b{:then}c{/await}',
		'{#await a catch { message } }{message}{:then c}{c}{/await}',
		'{ #await\na\nthen\n[b]\n}{b}{ :catch\nc\n}{c}{ /await }'
	].join('\n')],
	['places', ALL, 'the blocks inside elements, elements with an omitted end tag, components, special elements and blocks', true, [
		'<script>import C from "./C.svelte"; let a = [];</script>',
		'<svelte:head>{#if a}<meta name="b" content="c">{/if}</svelte:head>',
		'<div>{#if a}b{/if}{#each a as b}{b}{/each}{#key a}b{/key}{#await a}b{/await}</div>',
		'<ul><li>{#if a}b{/if}<li>{#each a as b}{b}{/each}</ul>',
		'<p>{#key a}b{/key}<p>{#await a}b{/await}<div>c</div>',
		'<C>{#if a}{#each a as b}{#key b}{#await b}c{/await}{/key}{/each}{/if}</C>',
		'<svelte:element this="b">{#each a as b}{#if b}c{/if}{:else}{#key a}d{/key}{/each}</svelte:element>',
		'{#snippet s()}{#await a}{#if a}b{/if}{:then c}{#each c as d}{d}{/each}{:catch}{#key a}e{/key}{/await}{/snippet}'
	].join('\n')],
	['places-omitted-end-tags', ALL, 'the blocks after elements with omitted end tags, inside elements that a start tag closes, and in a boundary', true, [
		'<table><tbody><tr><td>{#if a}b{/if}<td>{#each a as b}{b}{/each}<td>{#key a}c{/key}</table>',
		'<ul><li>{#key a}<p>{#if b}c{/if}<div>{#await a}d{/await}</div>{/key}<li>{#if a}<li>e</li>{/if}</ul>',
		'<svelte:boundary>{#await a}b{:then c}{#key c}d{/key}{/await}</svelte:boundary>'
	].join('\n')],

	['if-two-expressions', IF, 'a semicolon after the expression of an else if tag inside a list item', false, '<ul><li>{#if a}b{:else if c; d}e{/if}</ul>'],
	['if-no-space-negation', IF, 'no white space before the expression inside a special element', false, '<svelte:element this="b">{#if!a}b{/if}</svelte:element>'],
	['if-name-and-letters', IF, 'letters after the name of the block inside a key block', false, '{#key a}{#iffy a}b{/if}{/key}'],
	['if-as', IF, 'a context after the expression', false, '{#if a as b}c{/if}'],

	['if-after-omitted-end-tag', IF, 'a word after else in a table cell after a cell with an omitted end tag', false, '<table><tbody><tr><td>a<td>{#if a}b{:else c}d{/if}</table>'],

	['each-key-before-index', EACH, 'the key before the index', false, '{#each a as b (b), i}c{/each}'],
	['each-two-contexts', EACH, 'two contexts inside an element', false, '<div>{#each a as b as c}d{/each}</div>'],
	['each-two-keys', EACH, 'two keys inside an if block', false, '{#if a}{#each a as b (b) (c)}d{/each}{/if}'],
	['each-no-space', EACH, 'no white space before the expression', false, '{#each[1] as b}c{/each}'],

	['key-two-expressions', KEY, 'an expression and a word inside a list item', false, '<ul><li>{#key a as b}c{/key}</ul>'],
	['key-no-space', KEY, 'no white space before the expression inside a snippet block', false, '{#snippet s()}{#key(a)}b{/key}{/snippet}'],
	['key-close-letters', KEY, 'letters after the name in the closing tag inside an element', false, '<div>{#key a}b{/keyed}</div>'],

	['await-then-and-catch', AWAIT, 'then and catch in the opening tag', false, '{#await a then b catch c}d{/await}'],
	['await-clause-white-space', AWAIT, 'white space before the closing brace of a then clause without a value', false, '<div>{#await a}b{:then }c{/await}</div>'],
	['await-two-values', AWAIT, 'two values of a catch clause inside an each block', false, '{#each a as b}{#await b}c{:catch d, e}f{/await}{/each}'],
	['await-no-space', AWAIT, 'no white space before the expression', false, '{#await(a)}b{/await}']
];

const header = `// Generated by tools/lean-packages/09-control-flow-03.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg09ControlFlow03*.lean, Annex D.4, \`ast-blocks\`). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

const outs = await runAst(
	CASES.map(([, , , , source]) => ({ ...astItem(source), declarations: [] })),
	{ command: { cmd: process.env.SVELTE_MODEL_BIN ?? BIN, args: ['ast-blocks'], cwd: ROOT } }
);

let changed = 0;
const names = new Set();
for (const [i, [name, spec, description, accepted, source]] of CASES.entries()) {
	const o = outs[i];
	if (o.ok !== accepted) throw new Error(`${name}: the model ${o.ok ? 'accepts' : 'rejects'} the source text: ${JSON.stringify(o)}`);
	if (names.has(name)) throw new Error(`duplicate name ${name}`);
	names.add(name);
	const files = {
		'main.svelte': source,
		...(source.includes('./C.svelte') ? { 'C.svelte': '<slot />' } : {}),
		'test.js': `${header}
export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	${o.ok ? "kind: 'compile'" : `kind: 'compile-error',\n\terror: { code: ${JSON.stringify(o.error.code)} }`}
});
`
	};
	for (const [f, text] of Object.entries(files)) {
		const p = path.join(OUT, name, f);
		if (fs.existsSync(p) && fs.readFileSync(p, 'utf8') === text) continue;
		changed++;
		if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
		else {
			fs.mkdirSync(path.dirname(p), { recursive: true });
			fs.writeFileSync(p, text);
		}
	}
	for (const f of fs.existsSync(path.join(OUT, name)) ? fs.readdirSync(path.join(OUT, name)) : []) {
		if (f in files) continue;
		changed++;
		if (check) console.error(`extra: ${path.relative(ROOT, path.join(OUT, name, f))}`);
		else fs.rmSync(path.join(OUT, name, f), { recursive: true, force: true });
	}
}
for (const d of fs.existsSync(OUT) ? fs.readdirSync(OUT) : []) {
	if (names.has(d)) continue;
	changed++;
	if (check) console.error(`extra: ${path.relative(ROOT, path.join(OUT, d))}`);
	else fs.rmSync(path.join(OUT, d), { recursive: true, force: true });
}
console.log(`${names.size} tests, ${changed} files ${check ? 'would change' : 'changed'}`);
if (check && changed) process.exit(1);
