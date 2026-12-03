#!/usr/bin/env node
/**
 * The differential test of the classifier of syntax errors `syntaxErrorInt` (formal/lean/SvelteSyntax,
 * SyntaxIntErrors.lean, Annex D.4, the `ast-int` command) over the conformance suite
 * (spec/93-annex-d-formal/04-syntax.md, sec-annex-d-syntax-errors-int).
 *
 * Every test of tests/suite whose only component is `main.svelte` (besides `test.js`) is run with
 * `ast-int` and `ast-full`, with the answers of the external nonterminals of the JavaScript oracle
 * (front.js) and of the declaration oracle (as in gen-int-tests.js):
 *
 * - a `compile-error` test that the model rejects agrees when the code of `ast-int` is the
 *   expected code (a test that the model accepts expects an error of a later phase and is
 *   counted apart);
 * - any other test agrees when the model accepts the source text;
 * - the tests generated from this model (tests/suite/90-formal-syntax-int) are counted apart.
 *
 * The output lists the disagreements and the tests where `ast-int` and `ast-full` differ.
 *
 *   node tools/lean-syntax/diff-int.js [--filter <substring>] [--verbose] [--strict]
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from './front.js';
import { preprocess } from '../../grammar/externals.js';
import { JSParser, TSParser } from '../../grammar/reference.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const SUITE = path.join(ROOT, 'tests/suite');
const args = process.argv.slice(2);
const filter = args.includes('--filter') ? args[args.indexOf('--filter') + 1] : null;
const verbose = args.includes('--verbose');
const strict = args.includes('--strict');

/**
 * The answers of the declaration oracle (sec-externallexicaldeclaration steps 3 and 4), as in
 * gen-int-tests.js.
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

/** @type {string[]} */
const dirs = [];
const walk = (/** @type {string} */ d) => {
	for (const e of fs.readdirSync(d, { withFileTypes: true })) {
		const p = path.join(d, e.name);
		if (e.isDirectory()) walk(p);
		else if (e.name === 'test.js') dirs.push(path.dirname(p));
	}
};
walk(SUITE);

const rows = [];
const items = [];
let failedOracle = 0;
for (const dir of dirs.sort()) {
	const rel = path.relative(SUITE, dir);
	if (filter && !rel.includes(filter)) continue;
	const files = fs.readdirSync(dir).filter((f) => f !== 'test.js' && !f.startsWith('_'));
	if (files.length !== 1 || files[0] !== 'main.svelte') continue;
	const src = fs.readFileSync(path.join(dir, 'test.js'), 'utf8');
	const kind = /["']?kind["']?\s*:\s*['"]([a-z-]+)['"]/.exec(src)?.[1];
	if (!kind) continue;
	const code = kind === 'compile-error' ? /["']?error["']?\s*:\s*\{[^}]*?["']?code["']?\s*:\s*['"]([a-z_]+)['"]/.exec(src)?.[1] : undefined;
	const source = fs.readFileSync(path.join(dir, 'main.svelte'), 'utf8');
	try {
		const it = astItem(source);
		items.push({ ...it, declarations: declarations(source, it) });
		rows.push({ rel, kind, code, generated: rel.startsWith('90-formal-syntax-int') });
	} catch {
		failedOracle++;
	}
}

const outInt = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
const outFull = await runAst(items, { command: { cmd: BIN, args: ['ast-full'], cwd: ROOT } });

const stats = {};
const inc = (/** @type {string} */ k) => (stats[k] = (stats[k] ?? 0) + 1);
const disagreements = [];
const differ = [];
rows.forEach((r, i) => {
	const a = outInt[i];
	const f = outFull[i];
	const ci = a.ok ? null : a.error?.code ?? 'none';
	const cf = f.ok ? null : f.error?.code ?? 'none';
	const group = r.generated ? 'generated from the model' : 'independent';
	if (ci !== cf) differ.push({ test: r.rel, expected: r.code ?? r.kind, int: ci ?? 'accepted', full: cf ?? 'accepted' });
	if (r.kind === 'compile-error') {
		if (ci === null) inc(`${group}: compile-error accepted by the model (an error of a later phase)`);
		else if (ci === r.code) inc(`${group}: compile-error, same code`);
		else {
			inc(`${group}: compile-error, other code`);
			if (!r.generated) disagreements.push({ test: r.rel, expected: r.code, int: ci, full: cf ?? 'accepted' });
		}
	} else if (ci === null) inc(`${group}: ${r.kind} accepted`);
	else {
		inc(`${group}: ${r.kind} rejected`);
		if (!r.generated) disagreements.push({ test: r.rel, expected: r.kind, int: ci, full: cf ?? 'accepted' });
	}
});

console.log(`ast-int over the conformance suite (sec-annex-d-syntax-errors-int): ${rows.length} tests with one main.svelte (${failedOracle} left out: the oracle failed)`);
for (const [k, v] of Object.entries(stats).sort()) console.log(`  ${k}: ${v}`);
console.log(`  tests where ast-int and ast-full differ: ${differ.length}`);
for (const d of differ) console.log('  differ: ' + JSON.stringify(d));
for (const d of disagreements) console.log('  disagree: ' + JSON.stringify(d));
if (verbose) console.log(JSON.stringify(stats));
if (strict && disagreements.length) process.exit(1);
