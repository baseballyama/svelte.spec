#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-syntax-int) from the classifier of syntax
 * errors `syntaxErrorInt` of the Lean model of the syntax (formal/lean/SvelteSyntax,
 * SyntaxIntErrors.lean, Annex D.4, the `ast-int` command):
 *
 * - steps 1 and 2 of ExternalLexicalDeclaration end the word at a code point that is not an
 *   *IdentifierPart* (sec-externallexicaldeclaration, decl.invalid-type): the model accepts
 *   `{var$x}`-like expression tags, and the test is a `compile` test;
 * - each.continuation-precedence and await.continuation-precedence: the code of a continuation
 *   tag whose `:` is immediately followed by `else` (`then`, `catch`) after the else (then, catch)
 *   clause is `block_duplicate_clause`, whatever follows the word.
 *
 *   node tools/lean-syntax/gen-int-tests.js [--check] [--exe <svelte-model>]
 *
 * With --check, nothing is written; the script fails if a generated file would change. The
 * answers of the external nonterminals come from the JavaScript oracle (front.js); the answers of
 * the declaration oracle are computed with the ECMAScript parser of grammar/reference.js, as in
 * tools/lean-syntax/gen-full-tests.js.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from './front.js';
import { preprocess } from '../../grammar/externals.js';
import { JSParser, TSParser } from '../../grammar/reference.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-syntax-int');
const args = process.argv.slice(2);
const check = args.includes('--check');
const exe = args.includes('--exe') ? path.resolve(args[args.indexOf('--exe') + 1]) : BIN;

/**
 * The answers of the declaration oracle (sec-externallexicaldeclaration steps 3 and 4), as in
 * gen-full-tests.js.
 * @param {string} source
 * @param {any} item
 */
function declarations(source, item) {
	const pre = preprocess(source);
	const text = pre.text;
	/** @type {number[]} */
	const cpToU16 = [];
	for (let u = 0; u < text.length; u += /** @type {number} */ (text.codePointAt(u)) > 0xffff ? 2 : 1) cpToU16.push(u);
	cpToU16.push(text.length);
	const u16ToCp = new Map(cpToU16.map((u, c) => [u, c]));
	const out = [];
	for (const e of item.externals) {
		if (e.external !== 'lexicalDeclaration' || e.stop !== null) continue;
		const start = cpToU16[e.start];
		const Parser = /** @type {any} */ (pre.ts ? TSParser : JSParser);
		/** @type {any} */
		let statement;
		try {
			const p = new Parser({ sourceType: 'module', ecmaVersion: 16, locations: true, onComment: () => {} }, text, start);
			p.nextToken();
			statement = p.parseStatement(null, true, Object.create(null));
		} catch (/** @type {any} */ err) {
			const pos = typeof err?.pos === 'number' ? err.pos : start;
			out.push({ start: e.start, kind: 'parser', pos: u16ToCp.get(Math.min(pos, text.length)) ?? e.start });
			continue;
		}
		if (statement.type === 'ExpressionStatement') out.push({ start: e.start, kind: 'expressionStatement' });
		else if (!(statement.type === 'VariableDeclaration' && (statement.kind === 'let' || statement.kind === 'const')))
			out.push({ start: e.start, kind: 'otherStatement' });
	}
	return out;
}

/** @param {string} source */
const item = (source) => {
	const it = astItem(source);
	return { ...it, declarations: declarations(source, it) };
};

/** @param {string} names */
const script = (names) => `<script>\n${names.split(',').map((n) => `\tlet ${n} = 1;`).join('\n')}\n</script>\n\n`;

/**
 * @type {{ name: string, spec: string[], description: string, source: string }[]}
 */
const CASES = [
	// sec-externallexicaldeclaration steps 1 and 2 with IdentifierPart
	{ name: 'decl-var-dollar', spec: ['decl.invalid-type'], description: 'var followed by $ is not the word var (step 1 of ExternalLexicalDeclaration), so {var$x} is an expression tag', source: script('var$x') + '{var$x}' },
	{ name: 'decl-enum-non-ascii', spec: ['decl.invalid-type'], description: 'enum followed by a non-ASCII IdentifierPart is not the word enum', source: script('enumé') + '{enumé}' },
	{ name: 'decl-interface-zwj', spec: ['decl.invalid-type'], description: 'interface followed by U+200D (an IdentifierPart) is not the word interface', source: script('interface‍x') + '{interface‍x}' },
	{ name: 'decl-var-space', spec: ['decl.invalid-type'], description: 'var followed by white space is the word var', source: '{var x = 1}' },
	{ name: 'decl-let-dollar', spec: ['decl.invalid-type'], description: 'let followed by $ is not the word let (step 2), so {let$x} is an expression tag', source: script('let$x') + '{let$x}' },
	{ name: 'decl-var-dollar-parse-error', spec: ['decl.invalid-type', 'notation.external.lexical-declaration.error'], description: '{var$x +} is an expression tag whose expression does not parse, as {varx +}', source: '{var$x +}' },
	{ name: 'decl-var-dollar-eof', spec: ['decl.invalid-type'], description: '{var$x at the end of the source text is an expression tag without its closing brace, as {x', source: '{var$x' },
	{ name: 'decl-enum-non-ascii-mismatch', spec: ['decl.invalid-type'], description: '{enum\u00e9 )} is an expression tag closed by a parenthesis, as {x\u00e9 )}', source: '{enum\u00e9 )}' },
	// each.continuation-precedence
	{ name: 'each-elsewhere-after-else', spec: ['each.continuation-precedence', 'each.else-duplicate'], description: 'else followed by letters after the else clause of an each block', source: '{#each [1] as y}a{:else}b{:elsewhere}{/each}' },
	{ name: 'each-else-if-after-else', spec: ['each.continuation-precedence', 'each.else-duplicate'], description: 'else if after the else clause of an each block', source: '{#each [1] as y}a{:else}b{:else if c}{/each}' },
	{ name: 'each-else-eof-after-else', spec: ['each.continuation-precedence', 'each.else-duplicate'], description: '{:else at the end of the source text after the else clause of an each block', source: '{#each [1] as y}a{:else}b{:else' },
	{ name: 'each-then-after-else', spec: ['each.continuation-precedence', 'each.continuation-invalid'], description: '{:then} after the else clause of an each block is not an else tag, where the grammar tries no continuation tag', source: '{#each [1] as y}a{:else}b{:then}{/each}' },
	// await.continuation-precedence
	{ name: 'await-thenx-after-inline-then', spec: ['await.continuation-precedence', 'await.clause-duplicate'], description: 'then followed by letters in an await block whose opening tag has a then clause', source: '{#await p then v}a{:thenx}{/await}' },
	{ name: 'await-thenx-after-then', spec: ['await.continuation-precedence', 'await.clause-duplicate'], description: 'then followed by letters after a then clause', source: '{#await p}{:then}a{:thenx}{/await}' },
	{ name: 'await-then1-after-then', spec: ['await.continuation-precedence', 'await.clause-duplicate'], description: 'then followed by a digit after a then clause', source: '{#await p}{:then}a{:then1}{/await}' },
	{ name: 'await-then-eof-after-then', spec: ['await.continuation-precedence', 'await.clause-duplicate'], description: '{:then at the end of the source text after a then clause', source: '{#await p}{:then}a{:then' },
	{ name: 'await-catchy-after-catch', spec: ['await.continuation-precedence', 'await.clause-duplicate'], description: 'catch followed by letters after a catch clause', source: '{#await p}{:catch}a{:catchy}{/await}' },
	{ name: 'await-catchy-after-inline-catch', spec: ['await.continuation-precedence', 'await.clause-duplicate'], description: 'catch followed by letters in an await block whose opening tag has a catch clause', source: '{#await p catch e}a{:catchy}{/await}' },
	{ name: 'await-thenx-after-catch-then', spec: ['await.continuation-precedence', 'await.clause-duplicate'], description: 'then followed by letters after a then clause that follows a catch clause', source: '{#await p}{:catch}a{:then}b{:thenx}{/await}' },
	{ name: 'await-thenx-after-then-catch', spec: ['await.continuation-precedence', 'await.clause-duplicate'], description: 'then followed by letters after a then clause and a catch clause, where the grammar tries no continuation tag', source: '{#await p}{:then}a{:catch}b{:thenx}{/await}' },
	{ name: 'await-catchy-after-catch-then', spec: ['await.continuation-precedence', 'await.clause-duplicate'], description: 'catch followed by letters after a catch clause and a then clause', source: '{#await p}{:catch}a{:then}b{:catchy}{/await}' },
	{ name: 'await-else-after-then-catch', spec: ['await.continuation-invalid'], description: '{:else} after a then clause and a catch clause', source: '{#await p}{:then}a{:catch}b{:else}{/await}' },
	{ name: 'await-colon-eof-after-then-catch', spec: ['await.continuation-invalid'], description: '{: at the end of the source text after a then clause and a catch clause', source: '{#await p}{:then}a{:catch}b{:' },
	{ name: 'each-colon-eof-after-else', spec: ['each.continuation-invalid'], description: '{: at the end of the source text after the else clause of an each block', source: '{#each [1] as y}a{:else}b{:' },
	{ name: 'await-thenx-without-then', spec: ['await.continuation-precedence', 'notation.syntax-error.expected-whitespace'], description: 'without a then clause, {:thenx} is read as then and its pattern', source: '{#await p}a{:thenx}{/await}' },
	{ name: 'await-catchy-after-then', spec: ['await.continuation-precedence', 'notation.syntax-error.expected-whitespace'], description: 'catch followed by letters after a then clause but without a catch clause', source: '{#await p}{:then}a{:catchy}{/await}' }
];

const header = `// Generated by tools/lean-syntax/gen-int-tests.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, SyntaxIntErrors.lean, Annex D.4, \`ast-int\`). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

const outs = await runAst(CASES.map((c) => item(c.source)), { command: { cmd: exe, args: ['ast-int'], cwd: ROOT } });

/** @type {Array<{ name: string, files: Record<string, string> }>} */
const tests = [];
for (const [i, c] of CASES.entries()) {
	const o = outs[i];
	const expect = o.ok
		? `kind: 'compile',\n\twarnings: []`
		: `kind: 'compile-error',\n\terror: { code: ${JSON.stringify(o.error.code)} }`;
	tests.push({
		name: c.name,
		files: {
			'main.svelte': c.source,
			'test.js': `${header}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(c.description + ' (generated from the Lean model)')},
	${expect}
});
`
		}
	});
}

let changed = 0;
const names = new Set();
for (const t of tests) {
	if (names.has(t.name)) throw new Error(`duplicate name ${t.name}`);
	names.add(t.name);
	const dir = path.join(OUT, t.name);
	for (const [f, text] of Object.entries(t.files)) {
		const p = path.join(dir, f);
		const old = fs.existsSync(p) ? fs.readFileSync(p, 'utf8') : null;
		if (old === text) continue;
		changed++;
		if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
		else {
			fs.mkdirSync(dir, { recursive: true });
			fs.writeFileSync(p, text);
		}
	}
}
if (fs.existsSync(OUT)) {
	for (const d of fs.readdirSync(OUT)) {
		if (!names.has(d)) {
			changed++;
			if (check) console.error(`extra: ${path.relative(ROOT, path.join(OUT, d))}`);
			else fs.rmSync(path.join(OUT, d), { recursive: true, force: true });
		}
	}
}
for (const [i, c] of CASES.entries()) console.log(`${c.name}: ${outs[i].ok ? 'accepted' : outs[i].error.code}`);
console.log(`${tests.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
