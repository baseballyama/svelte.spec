#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-09-control-flow-01) for the codes of syntax
 * errors at block tags, from the Lean model of the syntax (formal/lean/SvelteSyntax/
 * Pkg09ControlFlow01*.lean, `svelte-model ast-blocks`):
 *
 * - unknown-*: `{#` that no block name follows, also after white space, before a marker and in
 *   several open constructs (block.unknown-type);
 * - continuation-*, key-*: a continuation tag whose innermost open construct is not an if, each or
 *   await block (block.continuation-placement, key.no-continuation);
 * - close-*: a closing tag with no open block, or with another name or text than that of the
 *   innermost open block (block.close-unexpected, block.close-mismatch);
 * - unclosed-*: the end of the source text in the content of a block or of an element
 *   (block.unclosed);
 * - expression-*: an expression that is missing or that something follows (block.expression);
 * - index-*, each-*, await-*: the index and the context of an each block and the values of an await
 *   block (each.index-identifier, each.pattern, await.pattern);
 * - eof-*: the end of the source text inside a block tag (block.eof-in-tag);
 * - placement-*: a block in an attribute value or in a textarea (block.invalid-placement).
 *
 *   node tools/lean-packages/09-control-flow-01.js [--check]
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
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-09-control-flow-01');
const check = process.argv.includes('--check');

const UNKNOWN = ['block.unknown-type'];
const CONT = ['block.continuation-placement'];
const KEY = ['key.no-continuation', 'block.continuation-placement'];
const CLOSE = ['block.close-unexpected'];
const MISMATCH = ['block.close-mismatch'];
const UNCLOSED = ['block.unclosed'];
const EXPR = ['block.expression'];
const INDEX = ['each.index-identifier'];
const EACH = ['each.pattern'];
const AWAIT = ['await.pattern'];
const EOF = ['block.eof-in-tag'];
// block.eof-in-tag does not mention the type parameters of a snippet; their codes are those of bracket matching
const TYPES = ['notation.external.snippet-parameters.type-parameters'];
const LITERAL = ['notation.external.bracket-matching.unterminated-string'];
const PLACE = ['block.invalid-placement'];

/** @type {[name: string, spec: string[], description: string, source: string][]} */
const CASES = [
	['unknown-name', UNKNOWN, 'a block with an unknown name', '{#foo x}{/foo}'],
	['unknown-space-after-hash', UNKNOWN, 'white space between # and the block name', '{# if x}a{/if}'],
	['unknown-space-before-hash', UNKNOWN, 'white space before # and an unknown name', '{ #foo}'],
	['unknown-empty', UNKNOWN, 'no name after #', '{#}'],
	['unknown-second-hash', UNKNOWN, 'a second # after #', '{##if x}a{/if}'],
	['unknown-colon', UNKNOWN, 'a : after #', '{#:else}'],
	['unknown-in-key', UNKNOWN, 'an unknown block name in a key block', '{#key a}{#iff b}{/iff}{/key}'],
	['unknown-in-list-item', UNKNOWN, 'an unknown block name in a paragraph in a list item whose end tags are omitted', '<ul><li>a<li><p>b{#Each c as d}{/Each}</ul>'],

	['continuation-root', CONT, 'an else tag at the component root', 'a{:else}b'],
	['continuation-element', CONT, 'an else tag in an element in an if block', '{#if x}<div>{:else}</div>{/if}'],
	['continuation-component', CONT, 'a then tag in a component in an await block', '<script>\n\tlet Foo, p;\n</script>\n\n{#await p}<Foo>{:then}</Foo>{/await}'],
	['continuation-snippet', CONT, 'an else tag in a snippet in an if block', '{#if x}{#snippet s()}a{:else}b{/snippet}{/if}'],
	['continuation-unknown-word', CONT, 'a continuation tag with an unknown word at the component root', '{:foo}'],
	['continuation-space', CONT, 'white space before the : of a continuation tag at the component root', '{ :else}'],
	['key-else', KEY, 'an else tag in a key block', '{#key a}b{:else}c{/key}'],
	['key-then-in-await', KEY, 'a then tag in a key block in an await block', '{#await p}{#key a}{:then}{/key}{/await}'],

	['close-root', CLOSE, 'a closing tag at the component root', 'a{/if}'],
	['close-after-block', CLOSE, 'a second closing tag after a block', '{#if x}a{/if}{/if}'],
	['close-in-element', CLOSE, 'a closing tag in an element in the block', '{#each a as b}<div>{/each}</div>'],
	['close-in-special-element', CLOSE, 'a closing tag in a special element', '<svelte:head>{/key}</svelte:head>'],
	['close-space', CLOSE, 'white space around the / of a closing tag in an element', '<div>{ / if}</div>'],
	['close-other-name', MISMATCH, 'the closing tag of another block', '{#if x}a{/each}'],
	['close-space-after-slash', MISMATCH, 'white space between / and the name in a closing tag', '{#if x}a{/ if}'],
	['close-extra', MISMATCH, 'something other than } after the name in a closing tag', '{#key x}a{/key x}'],
	['close-longer-name', MISMATCH, 'a longer name in a closing tag', '{#snippet s()}a{/snippets}'],
	['close-inner', MISMATCH, 'the closing tag of the outer block while the inner one is open', '{#await p}{#if x}a{/await}{/if}'],

	['close-comment-in-element', CLOSE, 'a comment after {, not a closing tag, in an element', '<div>{/* if */}</div>'],
	['close-comment-in-block', MISMATCH, 'a comment after {, not a closing tag, in a block', '{#if x}{/* if */}{/if}'],

	['unclosed-if', UNCLOSED, 'an if block that is not closed', '{#if x}a'],
	['unclosed-each-else', UNCLOSED, 'an each block that is not closed after its else tag', '<div>{#each a as b}c{:else}d'],
	['unclosed-snippet', UNCLOSED, 'a snippet block that is not closed, after a closed element', '{#snippet s()}<b>a</b>'],
	['unclosed-element-in-block', UNCLOSED, 'an element that is not closed in a block that is not closed', '{#key x}<div>a'],
	['unclosed-block-in-element', UNCLOSED, 'a block that is not closed in an element that is not closed', '<div>{#await p}a'],

	['expression-if-missing', EXPR, 'no expression in {#if }', '{#if }a{/if}'],
	['expression-if-extra', EXPR, 'an identifier after the expression of an if block', '{#if a b}c{/if}'],
	['expression-key-missing', EXPR, 'no expression in {#key }', '{#key }a{/key}'],
	['expression-key-extra', EXPR, 'a parenthesis after the expression of a key block', '{#key a)}b{/key}'],
	['expression-else-if-missing', EXPR, 'no expression in {:else if }', '{#if a}b{:else if }c{/if}'],
	['expression-else-if-extra', EXPR, 'an identifier after the expression of an else if tag', '{#if a}b{:else if c d}e{/if}'],
	['expression-each-missing', EXPR, 'no expression in {#each }', '{#each }a{/each}'],
	['expression-each-extra', EXPR, 'an identifier other than as after the expression of an each block', '{#each a of b}c{/each}'],
	['expression-each-key-missing', EXPR, 'no expression in the key of an each block', '{#each a as b ()}c{/each}'],
	['expression-each-key-extra', EXPR, 'an identifier after the expression of the key of an each block', '{#each a as b (c d)}e{/each}'],
	['expression-await-missing', EXPR, 'no expression in {#await }', '{#await }a{/await}'],
	['expression-await-extra', EXPR, 'an identifier other than then and catch after the expression of an await block', '{#await a b}c{/await}'],

	['expression-each-second-comma', EXPR, 'a second comma after the index of an each block', '{#each a as b, c, d}e{/each}'],
	['expression-each-key-rest', EXPR, 'an identifier after the key of an each block', '{#each a as b (c) d}e{/each}'],
	['expression-await-value-extra', EXPR, 'an identifier after the value of an inline then', '{#await a then b c}d{/await}'],

	['index-number', INDEX, 'a number as the index of an each block', '{#each a as b, 1}c{/each}'],
	['index-reserved', INDEX, 'a reserved word as the index of an each block', '{#each a as b, if}c{/each}'],
	['index-missing', INDEX, 'nothing after the comma of an each block', '{#each a as b, }c{/each}'],
	['index-pattern', INDEX, 'a destructuring pattern as the index of an each block', '{#each a as b, {c}}d{/each}'],
	['index-without-context-reserved', INDEX, 'a reserved word as the index of an each block without a context', '{#each a, class}b{/each}'],

	['each-context-missing', EACH, 'no context after as', '{#each a as }b{/each}'],
	['each-context-number', EACH, 'a number as the context', '{#each a as 1}b{/each}'],
	['each-context-reserved', EACH, 'a reserved word as the context', '{#each a as class}b{/each}'],
	['each-context-brackets', EACH, 'a context whose brackets do not match', '{#each a as [b}c{/each}'],
	['each-context-invalid', EACH, 'a bracketed context that is not a destructuring pattern', '{#each a as {b: 1}}c{/each}'],
	['await-then-reserved', AWAIT, 'a reserved word as the value of an inline then', '{#await p then class}a{/await}'],
	['await-then-number', AWAIT, 'a number as the value of an inline then', '{#await p then 1}a{/await}'],
	['await-catch-reserved', AWAIT, 'a reserved word as the error of an inline catch', '{#await p catch if}a{/await}'],
	['await-then-tag-missing', AWAIT, 'white space and no value in {:then }', '{#await p}{:then }a{/await}'],
	['await-then-tag-reserved', AWAIT, 'a reserved word as the value of a then tag', '{#await p}{:then if}a{/await}'],
	['await-catch-tag-reserved', AWAIT, 'a reserved word as the error of a catch tag', '{#await p}{:then v}{:catch if}a{/await}'],
	['await-catch-tag-string', AWAIT, 'a string as the error of a catch tag', "{#await p}{:catch 'a'}b{/await}"],
	['await-then-brackets', AWAIT, 'a value whose brackets do not match', '{#await p then [a}}b{/await}'],
	['await-then-tag-invalid', AWAIT, 'a bracketed value that is not a destructuring pattern', '{#await p}{:then {a: 1}}b{/await}'],

	['eof-hash', EOF, 'the end after {#', '{#'],
	['eof-name', EOF, 'the end in a block name', '<div>{#eac'],
	['eof-if-keyword', EOF, 'the end after {#if', '{#if'],
	['eof-snippet-keyword', EOF, 'the end after {#snippet', '{#snippet'],
	['eof-if-expression', EOF, 'the end after the expression of an if block', '{#if a'],
	['eof-key-expression', EOF, 'the end after the expression of a key block', '{#key a'],
	['eof-each-expression', EOF, 'the end after the expression of an each block', '{#each a'],
	['eof-each-as', EOF, 'the end after as', '{#each a as'],
	['eof-each-context', EOF, 'the end after the context of an each block', '{#each a as b'],
	['eof-each-context-open', EOF, 'the end in an unclosed bracket of the context of an each block', '{#each a as {b'],
	['eof-each-context-string', EOF, 'the end in an unclosed string in the context of an each block', "{#each a as {b = 'c"],
	['eof-each-comma', [...EOF, ...INDEX], 'the end after the comma of an each block', '{#each a as b,'],
	['eof-each-key', EOF, 'the end after the expression of the key of an each block', '{#each a as b (c'],
	['eof-if-expression-open', EOF, 'the end in the expression of an if block', '{#if (a'],
	['eof-each-context-template', EOF, 'the end in an unclosed template literal in the context of an each block', '{#each a as {b = `c${d}'],
	['eof-each-key-open', EOF, 'the end after the ( of the key of an each block', '{#each a as b ('],
	['eof-each-key-closed', EOF, 'the end after the key of an each block', '{#each a as b (c)'],
	['eof-await-expression', EOF, 'the end after the expression of an await block', '{#await p'],
	['eof-await-then', EOF, 'the end after an inline then', '{#await p then'],
	['eof-await-value', EOF, 'the end after the value of an inline then', '{#await p then a'],
	['eof-await-value-open', EOF, 'the end in an unclosed bracket of the value of an inline then', '{#await p then [a'],
	['eof-snippet-name', EOF, 'the end after the name of a snippet', '{#snippet a'],
	['eof-snippet-parameters', EOF, 'the end in the parameter list of a snippet', '{#snippet a('],
	['eof-snippet-type-parameters', EOF, 'the end after the type parameters of a snippet', '<script lang="ts"></script>\n\n{#snippet a<T>'],
	['eof-snippet-type-parameters-open', TYPES, 'the end in the unclosed type parameters of a snippet', '<script lang="ts"></script>\n\n{#snippet a<T'],
	['eof-snippet-type-parameters-string', LITERAL, 'the end in an unclosed string in the type parameters of a snippet', '<script lang="ts"></script>\n\n{#snippet a<T extends "b'],
	['eof-colon', EOF, 'the end after {: in an if block', '{#if a}b{:'],
	['eof-else', EOF, 'the end after {:else', '{#if a}b{:else'],
	['eof-else-if', EOF, 'the end after {:else if', '{#if a}b{:else if'],
	['eof-else-if-expression', EOF, 'the end after the expression of an else if tag', '{#if a}b{:else if c'],
	['eof-then-tag', EOF, 'the end after the value of a then tag', '{#await p}{:then a'],
	['eof-catch-tag', EOF, 'the end after {:catch', '{#await p}{:catch'],
	['eof-catch-tag-open', EOF, 'the end in an unclosed bracket of the error of a catch tag', '{#await p}{:catch {a'],
	['eof-slash', EOF, 'the end after {/ in a block', '{#if a}b{/'],
	['eof-close-name', EOF, 'the end after the name in a closing tag', '{#each a as b}c{/each'],

	['placement-quoted', PLACE, 'a block in a quoted attribute value', '<div class="a {#if x}b{/if}"></div>'],
	['placement-single-quoted', PLACE, 'a block in an attribute value in single quotes, after an expression', "<div class='{a}{#if x}b{/if}'></div>"],
	['placement-unquoted', PLACE, 'a block in an unquoted attribute value', '<div class=a{#if x}b{/if}></div>'],
	['placement-unquoted-start', PLACE, 'a block at the start of an unquoted attribute value', '<div class={#if x}b{/if}></div>'],
	['placement-directive', PLACE, 'a block in the value of a directive with modifiers', '<div style:color|important="{#if x}red{/if}"></div>'],
	['placement-component', PLACE, 'a block in an attribute value of a component, with an unknown block name', '<script>\n\tlet Foo;\n</script>\n\n<Foo a="{#foo}" />'],
	['placement-textarea', PLACE, 'a block in the content of a textarea', '<textarea>a{#if x}b{/if}</textarea>'],
	['placement-textarea-expression', PLACE, 'a block after an expression in the content of a textarea in a block', '{#key k}<textarea rows="2">{a} < {#each b as c}{/each}</textarea>{/key}']
];

const header = `// Generated by tools/lean-packages/09-control-flow-01.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg09ControlFlow01*.lean, Annex D.4, \`ast-blocks\`). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

const outs = await runAst(
	CASES.map(([, , , source]) => ({ ...astItem(source), declarations: [] })),
	{ command: { cmd: process.env.SVELTE_MODEL_BIN ?? BIN, args: ['ast-blocks'], cwd: ROOT } }
);

let changed = 0;
const names = new Set();
for (const [i, [name, spec, description, source]] of CASES.entries()) {
	const o = outs[i];
	if (o.ok) throw new Error(`${name}: the model accepts the source text`);
	if (names.has(name)) throw new Error(`duplicate name ${name}`);
	names.add(name);
	const files = {
		'main.svelte': source,
		'test.js': `${header}
export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'compile-error',
	error: { code: ${JSON.stringify(o.error.code)} }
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
}
for (const d of fs.existsSync(OUT) ? fs.readdirSync(OUT) : []) {
	if (names.has(d)) continue;
	changed++;
	if (check) console.error(`extra: ${path.relative(ROOT, path.join(OUT, d))}`);
	else fs.rmSync(path.join(OUT, d), { recursive: true, force: true });
}
console.log(`${names.size} tests, ${changed} files ${check ? 'would change' : 'changed'}`);
if (check && changed) process.exit(1);
