#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-09-control-flow-02) for the codes of the
 * continuation tags of if, each and await blocks, from the Lean model of the syntax
 * (formal/lean/SvelteSyntax/Pkg09ControlFlow02*.lean, `svelte-model ast-continuations`):
 *
 * - if-*: `{:elseif`, a continuation tag after the else clause, and one that the if block does not
 *   allow, in the order of if.continuation-precedence;
 * - each-*: the same for each blocks (each.else-duplicate, each.continuation-invalid,
 *   each.continuation-precedence);
 * - await-*: a second then or catch clause, also after one given in the opening tag, and other words
 *   (await.clause-duplicate, await.continuation-invalid, await.continuation-precedence);
 * - *-ts-*: the same tags where [TS] is true and the text before them has TypeScript syntax;
 * - *-allowed-*: near misses, continuation tags that the model reads: these must compile.
 *
 *   node tools/lean-packages/09-control-flow-02.js [--check]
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
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-09-control-flow-02');
const check = process.argv.includes('--check');

const ELSEIF = ['if.elseif-spelling'];
const IF_DUP = ['if.else-duplicate'];
const IF_BAD = ['if.continuation-invalid'];
const IF_ORDER = ['if.continuation-precedence'];
const EACH_DUP = ['each.else-duplicate'];
const EACH_BAD = ['each.continuation-invalid'];
const EACH_ORDER = ['each.continuation-precedence'];
const AWAIT_DUP = ['await.clause-duplicate'];
const AWAIT_BAD = ['await.continuation-invalid'];
const AWAIT_ORDER = ['await.continuation-precedence'];

const TS = '<script lang="ts"></script>';

/** The cases that the model must reject. @type {[name: string, spec: string[], description: string, source: string][]} */
const REJECTED = [
	['if-elseif', ELSEIF, 'elseif in one word', '{#if a}b{:elseif c}d{/if}'],
	['if-elseif-letters', ELSEIF, 'a longer word that begins with elseif, after white space', '{#if a}b{ :elseiffy}c{/if}'],
	['if-elseif-after-else-if', ELSEIF, 'elseif in one word after an else if clause', '{#if a}b{:else if c}d{:elseif e}f{/if}'],
	['if-else-twice', IF_DUP, 'a second else tag', '{#if a}b{:else}c{:else}d{/if}'],
	['if-else-if-after-else', IF_DUP, 'an else if tag after the else clause', '{#if a}b{:else if c}d{:else}<i>e</i>{:else if f}g{/if}'],
	['if-else-after-nested', IF_DUP, 'a second else tag after a closed if block with its own else clause', '{#if a}{:else}{#if b}{:else}{/if}{:else}{/if}'],
	['if-then', IF_BAD, 'a then tag in an if block', '{#if a}b{:then}c{/if}'],
	['if-else-prefix', IF_BAD, 'a part of the word else', '{#if a}b{:els}c{/if}'],
	['if-space-after-colon', IF_BAD, 'white space between : and else', '{#if a}b{: else}c{/if}'],
	['if-else-letters', IF_BAD, 'a longer word that begins with else', '{#if a}b{:elsewhere}c{/if}'],
	['if-else-extra', IF_BAD, 'a word other than if after else', '{#if a}b{:else c}d{/if}'],
	['if-else-if-parenthesis', IF_BAD, 'no white space after if in an else if tag', '{#if a}b{:else if(c)}d{/if}'],
	['if-else-if-letters', IF_BAD, 'a longer word that begins with if after else', '{#if a}b{:else iff c}d{/if}'],
	['if-else-eof', IF_BAD, 'the end after {:else', '{#if a}b{:else'],
	['if-else-if-eof', IF_BAD, 'the end after {:else if', '{#if a}b{:else if'],
	['if-ts-then', IF_BAD, 'a then tag after a TypeScript condition', `${TS}{#if a as any}b{:then}c{/if}`],
	['if-ts-else-extra', IF_BAD, 'a word after else, after a TypeScript condition', `${TS}{#if a as any}b{:else c}d{/if}`],
	['if-order-elseif-after-else', IF_ORDER, 'elseif in one word after the else clause', '{#if a}b{:else}c{:elseif d}e{/if}'],
	['if-order-then-after-else', IF_ORDER, 'a then tag after the else clause', '{#if a}b{:else}c{:then}d{/if}'],
	['if-order-letters-after-else', IF_ORDER, 'a longer word that begins with else after the else clause', '{#if a}b{:else}c{:elsewhere}d{/if}'],
	['if-order-parenthesis-after-else', IF_ORDER, 'no white space after if in an else if tag after the else clause', '{#if a}b{:else}c{:else if(d)}e{/if}'],
	['if-order-eof-after-else', IF_ORDER, 'the end after a second {:else', '{#if a}b{:else}c{:else'],

	['each-else-twice', EACH_DUP, 'a second else tag', '{#each a as b}c{:else}d{:else}e{/each}'],
	['each-then', EACH_BAD, 'a then tag in an each block', '{#each a as b}c{:then}d{/each}'],
	['each-else-if', EACH_BAD, 'an else if tag in an each block', '{#each a as b}c{:else if d}e{/each}'],
	['each-elseif', EACH_BAD, 'elseif in one word in an each block', '{#each a as b}c{:elseif d}e{/each}'],
	['each-else-letters', EACH_BAD, 'a longer word that begins with else', '{#each a as b}c{:elsewhere}d{/each}'],
	['each-space-after-colon', EACH_BAD, 'white space between : and else', '{#each a as b}c{: else}d{/each}'],
	['each-ts-else-extra', EACH_BAD, 'a word after else, after a TypeScript expression', `${TS}{#each a as any[] as b}c{:else d}e{/each}`],
	['each-order-then-after-else', EACH_ORDER, 'a then tag after the else clause', '{#each a as b}c{:else}d{:then}e{/each}'],
	['each-order-letters-after-else', EACH_ORDER, 'a longer word that begins with else after the else clause', '{#each a as b}c{:else}d{:elsewhere}e{/each}'],
	['each-order-else-if-after-else', EACH_ORDER, 'an else if tag after the else clause', '{#each a as b}c{:else}d{:else if e}f{/each}'],
	['each-order-eof-after-else', EACH_ORDER, 'the end after a second {:else', '{#each a as b}c{:else}d{:else'],

	['await-then-twice', AWAIT_DUP, 'a second then tag', '{#await p}a{:then b}c{:then d}e{/await}'],
	['await-then-after-inline', AWAIT_DUP, 'a then tag after a then clause in the opening tag', '{#await p then a}b{:then c}d{/await}'],
	['await-catch-after-inline', AWAIT_DUP, 'a catch tag after a catch clause in the opening tag', '{#await p catch}a{:catch b}c{/await}'],
	['await-then-after-catch', AWAIT_DUP, 'a second then tag after the catch clause', '{#await p then a}b{:catch c}d{:then e}f{/await}'],
	['await-catch-last', AWAIT_DUP, 'a second catch tag after both clauses', '{#await p}{:catch a}b{:then c}d{:catch e}f{/await}'],
	['await-else', AWAIT_BAD, 'an else tag in an await block without clauses', '{#await p}a{:else}b{/await}'],
	['await-then-prefix', AWAIT_BAD, 'a part of the word then', '{#await p}a{:the}b{/await}'],
	['await-catch-prefix', AWAIT_BAD, 'a part of the word catch', '{#await p}a{:catc}b{/await}'],
	['await-space-after-colon', AWAIT_BAD, 'white space between : and then', '{#await p}a{: then}b{/await}'],
	['await-else-after-then', AWAIT_BAD, 'an else tag after the then clause', '{#await p}a{:then b}c{:else}d{/await}'],
	['await-else-after-catch', AWAIT_BAD, 'an else tag after a catch clause in the opening tag', '{#await p catch a}b{:else}c{/await}'],
	['await-else-last', AWAIT_BAD, 'an else tag after both clauses', '{#await p}{:then a}b{:catch c}d{:else}e{/await}'],
	['await-ts-else', AWAIT_BAD, 'an else tag after a TypeScript expression', `${TS}{#await p as any}a{:else}b{/await}`],
	['await-order-then-letters', AWAIT_ORDER, 'a longer word that begins with then, no then clause', '{#await p}a{:thenx}b{/await}'],
	['await-order-catch-letters', AWAIT_ORDER, 'a longer word that begins with catch, no catch clause', '{#await p then a}b{:catch1}c{/await}'],
	['await-order-letters-after-then', AWAIT_ORDER, 'a longer word that begins with then after the then clause', '{#await p}a{:then b}c{:thenx}d{/await}'],
	['await-order-letters-after-catch', AWAIT_ORDER, 'a longer word that begins with catch after both clauses', '{#await p then a}b{:catch c}d{:catch1}e{/await}'],
	['await-order-eof-after-then', AWAIT_ORDER, 'the end after a second {:then', '{#await p then a}b{:then'],
	['await-order-reserved-after-catch', AWAIT_ORDER, 'a reserved word in a second catch tag', '{#await p}{:catch a}b{:catch if}c{/await}']
];

/** Near misses, which the model must match. @type {typeof REJECTED} */
const ACCEPTED = [
	['if-allowed-else-if-space', [...IF_BAD, ...ELSEIF], 'white space around if, and before } in an else tag', '{#if a}b{:else  if (c)}d{:else\t}e{/if}'],
	['if-allowed-else-nested', IF_DUP, 'an else clause in an if block inside the else clause of another', '{#if a}b{:else}{#if c}d{:else}e{/if}{/if}'],
	['if-allowed-else-after-else-ifs', IF_ORDER, 'an else tag after two else if tags', '{#if a}b{:else if c}d{ :else if e}f{ :else}g{/if}'],
	['each-allowed-else-space', [...EACH_BAD, ...EACH_ORDER], 'white space before :else and before }', '{#each a as b}c{ :else }d{/each}'],
	['each-allowed-else-nested', EACH_DUP, 'an else clause in an each block inside the else clause of another', '{#each a as b}c{:else}{#each d as e}f{:else}g{/each}{/each}'],
	['await-allowed-catch-first', [...AWAIT_DUP, ...AWAIT_BAD], 'a catch tag and then a then tag', '{#await p}a{:catch b}c{:then d}e{/await}'],
	['await-allowed-then-after-inline-catch', AWAIT_DUP, 'a then tag after a catch clause in the opening tag', '{#await p catch a}b{:then c}d{/await}'],
	['await-allowed-catch-after-inline-then', AWAIT_DUP, 'a catch tag after a then clause in the opening tag', '{#await p then a}b{:catch c}d{/await}'],
	['await-allowed-no-values', AWAIT_ORDER, 'then and catch immediately followed by }', '{#await p}a{:then}b{:catch}c{/await}']
];
const CASES = [...REJECTED, ...ACCEPTED];

const header = `// Generated by tools/lean-packages/09-control-flow-02.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg09ControlFlow02*.lean, Annex D.4, \`ast-continuations\`). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

const outs = await runAst(
	CASES.map(([, , , source]) => ({ ...astItem(source), declarations: [] })),
	{ command: { cmd: process.env.SVELTE_MODEL_BIN ?? BIN, args: ['ast-continuations'], cwd: ROOT } }
);

let changed = 0;
const names = new Set();
for (const [i, [name, spec, description, source]] of CASES.entries()) {
	const o = outs[i];
	const accepted = i >= REJECTED.length;
	if (o.ok !== accepted) throw new Error(`${name}: the model ${o.ok ? 'accepts' : 'rejects'} the source text`);
	if (names.has(name)) throw new Error(`duplicate name ${name}`);
	names.add(name);
	const files = {
		'main.svelte': source,
		'test.js': `${header}
export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
${accepted ? `	kind: 'compile'` : `	kind: 'compile-error',
	error: { code: ${JSON.stringify(o.error.code)} }`}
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
