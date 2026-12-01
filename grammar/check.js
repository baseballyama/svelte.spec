#!/usr/bin/env node
// `pnpm test:grammar`: extract the spec grammar, check it is well formed, and
// run the differential test against the reference parser.
//
//   node grammar/check.js [options]
//   node grammar/check.js --try <Nonterminal> <input> [--ts] [--prefix]
//
// See grammar/README.md.

import fs from 'node:fs';
import path from 'node:path';
import { parseArgs } from 'node:util';
import { extractGrammar, listMarkdown as listMarkdownFiles } from './extract.js';
import { checkGrammar, START_SYMBOL } from './wellformed.js';
import { externals, detectTypeScript, preprocess } from './externals.js';
import { compileGrammar } from './peg.js';
import { runDifferential, repoRoot, defaultReferenceRepo, snippetAt } from './differential.js';
import { generateAnnexA, ANNEX_FILE } from '../tools/gen-annex-a.js';

const { values, positionals } = parseArgs({
	allowPositionals: true,
	options: {
		'spec-dir': { type: 'string' },
		'allow-incomplete': { type: 'boolean', default: false },
		'skip-diff': { type: 'boolean', default: false },
		'no-diff': { type: 'boolean', default: false },
		filter: { type: 'string' },
		'reference-repo': { type: 'string' },
		report: { type: 'string' },
		examples: { type: 'string' },
		categories: { type: 'string' },
		try: { type: 'string' },
		file: { type: 'string' },
		ts: { type: 'boolean' },
		js: { type: 'boolean' },
		prefix: { type: 'boolean', default: false },
		preprocess: { type: 'boolean', default: false },
		depth: { type: 'string' },
		'print-grammar': { type: 'boolean', default: false },
		'check-annex': { type: 'boolean', default: false },
		help: { type: 'boolean', short: 'h', default: false }
	}
});

if (values.help) {
	console.log(`usage:
  node grammar/check.js [--spec-dir DIR] [--allow-incomplete] [--skip-diff]
                        [--filter SUBSTRING] [--reference-repo DIR] [--report FILE]
                        [--examples N] [--categories N] [--print-grammar]
  node grammar/check.js --check-annex
  node grammar/check.js [--spec-dir DIR] --try NONTERMINAL (INPUT | --file FILE)
                        [--ts | --js] [--prefix] [--preprocess] [--depth N]

  --spec-dir DIR        directory with the spec markdown (default: spec/)
  --allow-incomplete    report undefined / unreachable nonterminals as warnings
  --skip-diff           skip the differential test (alias: --no-diff)
  --check-annex         only check that ${ANNEX_FILE} (Annex A) is up to date
                        (the normal mode checks it too, for the default spec/)
  --filter S            only corpus files whose path contains S
  --try NT INPUT        parse INPUT from nonterminal NT and print the parse tree,
                        or the furthest failure with the expected tokens
  --file FILE           read the --try input from FILE
  --ts, --js            set / clear the [TS] parameter (default: detected from the input)
  --prefix              --try: accept a match that does not consume the whole input
  --preprocess          --try: strip a BOM and trailing white space first (as for Component)
  --depth N             --try: limit the printed tree depth`);
	process.exit(0);
}

const specDir = path.resolve(values['spec-dir'] ?? path.join(repoRoot, 'spec'));
const isMainSpec = specDir === path.join(repoRoot, 'spec');

/** Annex A is generated from the grammar blocks; it must match them. */
function annexIsCurrent() {
	const file = path.join(repoRoot, ANNEX_FILE);
	const current = fs.existsSync(file) ? fs.readFileSync(file, 'utf8') : null;
	return current === generateAnnexA(specDir);
}

if (values['check-annex']) {
	if (!annexIsCurrent()) {
		console.error(`error: ${ANNEX_FILE} is out of date; run \`pnpm gen:annex-a\``);
		process.exit(1);
	}
	console.log(`grammar: ${ANNEX_FILE} is up to date`);
	process.exit(0);
}
const rel = (/** @type {string} */ p) => path.relative(process.cwd(), p) || '.';
const fmtLoc = (/** @type {any} */ loc) => (loc ? `${loc.file}:${loc.line}:${loc.column}: ` : '');

// ---------------------------------------------------------------------------
// extraction + well-formedness
// ---------------------------------------------------------------------------

const extracted = extractGrammar(specDir, { relativeTo: process.cwd() });

if (values['print-grammar']) {
	for (const p of extracted.productions) console.log(`${p.source}\n    -- ${p.loc.file}:${p.loc.line}`);
}

let errors = 0;
let warnings = 0;
for (const e of extracted.errors) {
	console.error(`error: ${e.message}`);
	errors++;
}

const checked = checkGrammar(extracted.productions, externals, {
	allowIncomplete: values['allow-incomplete']
});

// ---------------------------------------------------------------------------
// --try mode
// ---------------------------------------------------------------------------

if (values.try !== undefined) {
	if (errors) process.exit(1);
	const start = values.try;
	let input = values.file !== undefined ? fs.readFileSync(values.file, 'utf8') : positionals[0];
	if (input === undefined) {
		console.error('error: --try needs an input string (or --file FILE)');
		process.exit(2);
	}
	const forced = values.ts ? true : values.js ? false : undefined;
	let ts = forced ?? detectTypeScript(input);
	if (values.preprocess) {
		const pre = preprocess(input);
		input = pre.text;
		ts = forced ?? pre.ts;
	}
	for (const d of checked.diagnostics) {
		if (d.level === 'error' && d.code !== 'unreachable' && d.code !== 'undefined-nonterminal') {
			console.error(`${d.level}: ${fmtLoc(d.loc)}${d.message}`);
		}
	}
	const grammar = compileGrammar(extracted.productions, externals);
	if (!grammar.has(start)) {
		console.error(`error: nonterminal ${start} is not defined in ${rel(specDir)}`);
		process.exit(2);
	}
	let result;
	try {
		result = grammar.parse(input, start, { ts, requireEnd: !values.prefix });
	} catch (/** @type {any} */ e) {
		console.error(`error: ${e.message}`);
		process.exit(2);
	}
	const toU16 = (/** @type {number} */ cp) => result.cpToU16[Math.min(cp, result.length)];
	if (result.ok) {
		const maxDepth = values.depth ? Number(values.depth) : Infinity;
		/** @param {import('./peg.js').Node} node @param {number} depth */
		const print = (node, depth) => {
			const s = toU16(node.start);
			const e = toU16(node.end);
			let text = JSON.stringify(input.slice(s, e));
			if (text.length > 60) text = text.slice(0, 40) + '…' + text.slice(-15);
			console.log(`${'  '.repeat(depth)}${node.name} [${s},${e}) ${text}`);
			if (depth + 1 < maxDepth) for (const c of node.children) print(c, depth + 1);
		};
		if (result.tree) print(result.tree, 0);
		console.log(
			`\nOK: ${start} matched [0,${toU16(result.end)}) of ${input.length} UTF-16 code units${ts ? ' ([TS])' : ''}`
		);
		process.exit(0);
	} else {
		const pos = toU16(Math.max(result.failure.pos, 0));
		console.log(
			result.end >= 0
				? `FAIL: ${start} matched only [0,${toU16(result.end)}) of ${input.length}`
				: `FAIL: ${start} does not match`
		);
		console.log(`furthest failure at offset ${pos}${ts ? ' ([TS])' : ''}:`);
		console.log(snippetAt(input, pos).split('\n').map((l) => '  ' + l).join('\n'));
		console.log(`expected one of:`);
		for (const x of result.failure.expected) console.log(`  ${x}`);
		if (result.failure.rules.length) console.log(`while matching: ${result.failure.rules.join(' > ')}`);
		process.exit(1);
	}
}

// ---------------------------------------------------------------------------
// normal mode
// ---------------------------------------------------------------------------

for (const d of checked.diagnostics) {
	const line = `${d.level}: ${fmtLoc(d.loc)}${d.message}  [${d.code}]`;
	if (d.level === 'error') {
		console.error(line);
		errors++;
	} else {
		console.warn(line);
		warnings++;
	}
}

// Annex A and the clause ids cited by the differential test's allow lists
if (isMainSpec) {
	if (!annexIsCurrent()) {
		console.error(`error: ${ANNEX_FILE} is out of date; run \`pnpm gen:annex-a\`  [annex-a]`);
		errors++;
	}
	const ids = new Set();
	for (const file of listMarkdownFiles(specDir)) {
		const text = fs.readFileSync(file, 'utf8');
		for (const m of text.matchAll(/^id:\s*(sec-[a-z0-9-]+)\s*$/gm)) ids.add(m[1]);
		for (const m of text.matchAll(/\{#(sec-[a-z0-9-]+)\}/g)) ids.add(m[1]);
	}
	for (const [json, key] of [
		['early-error-codes.json', 'codes'],
		['reference-defects.json', 'files']
	]) {
		const data = JSON.parse(fs.readFileSync(path.join(import.meta.dirname, json), 'utf8'))[key];
		for (const [name, entry] of Object.entries(data)) {
			if (!entry || typeof entry.clause !== 'string' || !ids.has(entry.clause)) {
				console.error(`error: grammar/${json}: ${name} must cite an existing clause id (got ${JSON.stringify(entry?.clause)})  [allow-list]`);
				errors++;
			}
		}
	}
}

const nBlocks = extracted.blocks.length;
const nProductions = extracted.productions.length;
console.log(
	`grammar: ${nBlocks} normative block(s) (${extracted.informative} informative skipped), ` +
		`${nProductions} production(s) from ${rel(specDir)}; ${errors} error(s), ${warnings} warning(s)`
);

if (nBlocks === 0) {
	console.log('grammar: no grammar blocks found; nothing to check (pass).');
	process.exit(errors ? 1 : 0);
}

if (!checked.hasStart) {
	console.log(
		`grammar: start symbol ${START_SYMBOL} is not defined yet; reachability and the differential test are skipped.`
	);
	process.exit(errors ? 1 : 0);
}

if (errors) {
	console.error('grammar: not well formed; the differential test is skipped.');
	process.exit(1);
}

if (values['skip-diff'] || values['no-diff']) process.exit(0);

const referenceRepo = path.resolve(values['reference-repo'] ?? defaultReferenceRepo);
if (!fs.existsSync(path.join(referenceRepo, 'packages/svelte/tests'))) {
	console.error(
		`error: reference test corpus not found at ${referenceRepo}/packages/svelte/tests ` +
			`(set --reference-repo or SVELTE_REPO to a checkout of sveltejs/svelte at the pinned version)`
	);
	process.exit(1);
}

const grammar = compileGrammar(extracted.productions, externals);
const report = runDifferential(grammar, {
	referenceRepo,
	filter: values.filter,
	reportPath: values.report ? path.resolve(values.report) : undefined,
	specDir,
	// the reference defects name files of the main specification's corpus entries
	referenceDefects: isMainSpec ? undefined : new Set(),
	maxExamples: values.examples ? Number(values.examples) : undefined,
	maxCategories: values.categories ? Number(values.categories) : undefined
});

process.exit(report.summary.mismatch || report.summary.staleDefects ? 1 : 0);
