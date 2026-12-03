#!/usr/bin/env node
// Generates formal/lean/SvelteSyntax/Grammar.lean (Annex D.4) from the normative
// `grammar` blocks of the specification, as extracted by grammar/extract.js.
//
//   node tools/gen-lean-grammar.js           write the Lean file
//   node tools/gen-lean-grammar.js --check   exit 1 if the file is missing or out of date
//
// The Lean file defines `SvelteSyntax.Generated.grammar : SvelteSyntax.Grammar`
// (one `Expr` per production, nonterminals and captures as indices), the index
// of the goal symbol `Component`, the certificates that the Lean checker
// `SvelteSyntax.checkWellFormed` / `checkReachable` verifies at build time (the
// nullable nonterminals, a rank that decreases along left calls, and a spanning
// tree of the reference graph), and the nonterminals of grammar/node-map.js
// (the node tree shape of `svelte-model parse`).
//
// The generator refuses (exit 1) to write a grammar that is not well formed:
// a duplicate or undefined nonterminal, an unknown external nonterminal, left
// recursion, a repetition of a nullable expression, or a nonterminal that is not
// reachable from `Component`. `node grammar/check.js` reports the same problems
// with locations.

import fs from 'node:fs';
import path from 'node:path';
import { extractGrammar } from '../grammar/extract.js';
import { grammarKinds } from '../grammar/node-map.js';

const root = path.resolve(import.meta.dirname, '..');
export const LEAN_GRAMMAR_FILE = path.join('formal', 'lean', 'SvelteSyntax', 'Grammar.lean');
const GOAL = 'Component';

/**
 * @typedef {import('../grammar/parse-notation.js').Expr} Expr
 * @typedef {import('../grammar/parse-notation.js').Production} Production
 */

/** External nonterminal name -> constructor of `SvelteCore.External`. */
const EXTERNALS = /** @type {Record<string, string>} */ ({
	Expression: 'expression',
	EachBlockExpression: 'eachBlockExpression',
	Pattern: 'pattern',
	SnippetParameters: 'snippetParameters',
	LexicalDeclaration: 'lexicalDeclaration',
	Program: 'program',
	StyleSheet: 'styleSheet',
	UnicodeIDStart: 'unicodeIDStart',
	UnicodeIDContinue: 'unicodeIDContinue',
	UnicodeUppercaseLetter: 'unicodeUppercaseLetter'
});

/** `SvelteSyntax.External.mayBeEmpty` (formal/lean/SvelteSyntax/WellFormed.lean). */
const MAY_BE_EMPTY = new Set(['Program', 'StyleSheet']);

/**
 * The id of the clause or sub-clause that contains line `lineIndex` (0-based):
 * the closest heading `{#id}` above it, or the file's frontmatter id.
 * @param {string[]} lines
 * @param {number} lineIndex
 */
function enclosingId(lines, lineIndex) {
	for (let i = lineIndex; i >= 0; i--) {
		const m = /^#{1,6}\s.*\{#(sec-[a-z0-9-]+)\}\s*$/.exec(lines[i]);
		if (m) return m[1];
	}
	const fm = /^---\r?\n[\s\S]*?^id:\s*(sec-[a-z0-9-]+)\s*$/m.exec(lines.join('\n'));
	return fm ? fm[1] : null;
}

/**
 * @param {Expr} e
 * @param {(e: Expr) => void} visit
 */
function walk(e, visit) {
	visit(e);
	if (e.type === 'choice') e.alts.forEach((x) => walk(x, visit));
	else if (e.type === 'seq') e.items.forEach((x) => walk(x, visit));
	else if ('expr' in e) walk(e.expr, visit);
}

/**
 * Build the Lean source text.
 * @param {string} [specDir]
 */
export function generateLeanGrammar(specDir = path.join(root, 'spec')) {
	const { productions, errors } = extractGrammar(specDir, { relativeTo: root });
	/** @type {string[]} */
	const problems = errors.map((e) => e.message);

	/** @type {Map<string, number>} */
	const ids = new Map();
	/** @type {Production[]} */
	const rules = [];
	for (const p of productions) {
		if (ids.has(p.name)) {
			problems.push(`${p.loc.file}:${p.loc.line}: ${p.name} is defined more than once`);
			continue;
		}
		ids.set(p.name, rules.length);
		rules.push(p);
	}
	/** @type {Map<string, number>} */
	const captureIds = new Map();
	for (const p of rules) {
		walk(p.expr, (e) => {
			if (e.type === 'ref' && !ids.has(e.name)) {
				problems.push(`${e.loc.file}:${e.loc.line}: ${e.name} is referenced by ${p.name} but not defined`);
			} else if (e.type === 'ext' && !(e.name in EXTERNALS)) {
				problems.push(`${e.loc.file}:${e.loc.line}: unknown external nonterminal @${e.name}`);
			} else if ((e.type === 'capture' || e.type === 'backref') && !captureIds.has(e.name)) {
				captureIds.set(e.name, captureIds.size);
			}
		});
	}
	const goal = ids.get(GOAL);
	if (goal === undefined) problems.push(`the goal symbol ${GOAL} is not defined`);
	if (problems.length) return { text: null, problems };

	// ---- certificates (mirroring SvelteSyntax.nullableB / firstCallsB / refsB) ----
	const n = rules.length;
	const nullable = new Array(n).fill(false);
	/** @param {Expr} e @returns {boolean} */
	const isNullable = (e) => {
		switch (e.type) {
			case 'lit':
				return e.cps.length === 0;
			case 'class':
			case 'any':
				return false;
			case 'ref':
				return nullable[/** @type {number} */ (ids.get(e.name))];
			case 'ext':
				return MAY_BE_EMPTY.has(e.name);
			case 'backref':
				return true;
			case 'capture':
			case 'plus':
				return isNullable(e.expr);
			case 'seq':
				return e.items.every(isNullable);
			case 'choice':
				return e.alts.some(isNullable);
			default: // opt, star, and, not
				return true;
		}
	};
	for (let changed = true; changed; ) {
		changed = false;
		rules.forEach((p, k) => {
			if (!nullable[k] && isNullable(p.expr)) nullable[k] = changed = true;
		});
	}
	/** @param {Expr} e @param {Set<number>} out */
	const firstCalls = (e, out) => {
		switch (e.type) {
			case 'ref':
				out.add(/** @type {number} */ (ids.get(e.name)));
				break;
			case 'seq':
				for (const item of e.items) {
					firstCalls(item, out);
					if (!isNullable(item)) break;
				}
				break;
			case 'choice':
				e.alts.forEach((a) => firstCalls(a, out));
				break;
			case 'capture':
			case 'opt':
			case 'star':
			case 'plus':
			case 'and':
			case 'not':
				firstCalls(e.expr, out);
				break;
		}
	};
	const left = rules.map((p) => {
		const out = new Set();
		firstCalls(p.expr, out);
		return [...out];
	});
	// rank: length of the longest left-call path (fails on a cycle)
	const rank = new Array(n).fill(-1);
	const onStack = new Array(n).fill(false);
	/** @param {number} k @returns {number} */
	const rankOf = (k) => {
		if (rank[k] >= 0) return rank[k];
		if (onStack[k]) throw new Error(`left recursion through ${rules[k].name}`);
		onStack[k] = true;
		let r = 0;
		for (const m of left[k]) r = Math.max(r, rankOf(m) + 1);
		onStack[k] = false;
		return (rank[k] = r);
	};
	try {
		for (let k = 0; k < n; k++) rankOf(k);
	} catch (/** @type {any} */ e) {
		return { text: null, problems: [e.message] };
	}
	rules.forEach((p) =>
		walk(p.expr, (e) => {
			if ((e.type === 'star' || e.type === 'plus') && isNullable(e.expr)) {
				problems.push(`${e.loc.file}:${e.loc.line}: repetition of a nullable expression in ${p.name}`);
			}
		})
	);
	// reachability: BFS spanning tree from the goal
	const parent = new Array(n).fill(0);
	const depth = new Array(n).fill(-1);
	depth[/** @type {number} */ (goal)] = 0;
	const queue = [/** @type {number} */ (goal)];
	while (queue.length) {
		const a = /** @type {number} */ (queue.shift());
		walk(rules[a].expr, (e) => {
			if (e.type !== 'ref') return;
			const b = /** @type {number} */ (ids.get(e.name));
			if (depth[b] < 0) {
				depth[b] = depth[a] + 1;
				parent[b] = a;
				queue.push(b);
			}
		});
	}
	rules.forEach((p, k) => {
		if (depth[k] < 0) problems.push(`${p.loc.file}:${p.loc.line}: ${p.name} is not reachable from ${GOAL}`);
	});
	if (problems.length) return { text: null, problems };

	// ---- Lean text ----
	/** @param {Expr} e @returns {string} */
	const term = (e) => {
		switch (e.type) {
			case 'lit':
				return `.lit [${e.cps.join(', ')}] ${e.ci ? 'true' : 'false'}`;
			case 'class':
				return `.cls ${e.negated ? 'true' : 'false'} [${e.ranges.map(([a, b]) => `(${a}, ${b})`).join(', ')}]`;
			case 'any':
				return '.any';
			case 'ref':
				return `.ref ${ids.get(e.name)}`;
			case 'ext':
				return `.ext .${EXTERNALS[e.name]}`;
			case 'backref':
				return `.backref ${captureIds.get(e.name)}`;
			case 'capture':
				return `.capture ${captureIds.get(e.name)} (${term(e.expr)})`;
			case 'seq':
				return nest('seq', e.items.map(term));
			case 'choice':
				return nest('choice', e.alts.map(term));
			default:
				return `.${e.type} (${term(e.expr)})`;
		}
	};
	/** @param {string} op @param {string[]} parts */
	const nest = (op, parts) =>
		parts.length === 1 ? parts[0] : `.${op} (${parts[0]}) (${nest(op, parts.slice(1))})`;
	/** @param {string} s */
	const comment = (s) => s.replace(/-\//g, '- /').replace(/\/-/g, '/ -');

	/** @type {Map<string, string[]>} */
	const fileLines = new Map();
	const clauseOf = (/** @type {Production} */ p) => {
		const file = path.join(root, p.loc.file);
		if (!fileLines.has(file)) fileLines.set(file, fs.readFileSync(file, 'utf8').split(/\r?\n/));
		return enclosingId(/** @type {string[]} */ (fileLines.get(file)), p.loc.line - 1);
	};

	const nodeKinds = Object.keys(grammarKinds)
		.filter((k) => ids.has(k))
		.map((k) => /** @type {number} */ (ids.get(k)))
		.sort((a, b) => a - b);

	/** @type {string[]} */
	const out = [];
	out.push('/-');
	out.push('  GENERATED by tools/gen-lean-grammar.js from the normative grammar blocks of spec/');
	out.push('  (grammar/extract.js). Do not edit; run `node tools/gen-lean-grammar.js`.');
	out.push('');
	out.push('  Annex D.4 (SvelteSyntax): the grammar of the specification (sec-grammar-notation-productions)');
	out.push('  as a `SvelteSyntax.Grammar`, with the certificates of its well-formedness');
	out.push('  (sec-grammar-notation-well-formedness) and the nonterminals of the parse tree shape of');
	out.push('  grammar/node-map.js. See spec/93-annex-d-formal/04-syntax.md.');
	out.push('-/');
	out.push('import SvelteSyntax.Check');
	out.push('');
	out.push('namespace SvelteSyntax.Generated');
	out.push('');
	out.push('open SvelteSyntax SvelteCore');
	out.push('');
	rules.forEach((p, k) => {
		const clause = clauseOf(p);
		out.push(`/-- Nonterminal ${k}, defined in ${p.loc.file}:${p.loc.line}${clause ? ` (${clause})` : ''}:`);
		out.push('');
		out.push('```');
		out.push(...comment(p.source).split('\n'));
		out.push('```');
		out.push('-/');
		out.push(`def rule${k} : Expr :=`);
		out.push(`  ${term(p.expr)}`);
		out.push('');
	});
	out.push('/-- The grammar of the specification (sec-grammar-notation-productions): every normative');
	out.push('    production, in the order of grammar/extract.js, with nonterminals and capture names as');
	out.push('    indices. -/');
	out.push('def grammar : Grammar where');
	out.push(`  names := #[${rules.map((p) => JSON.stringify(p.name)).join(', ')}]`);
	out.push(`  rules := #[${rules.map((_, k) => `rule${k}`).join(', ')}]`);
	out.push(`  captures := #[${[...captureIds.keys()].map((x) => JSON.stringify(x)).join(', ')}]`);
	out.push('');
	out.push('/-- The index of the goal symbol `Component` (sec-grammar-notation-goal). -/');
	out.push(`def goal : Nat := ${goal}`);
	out.push('');
	out.push('/-- The certificates of the well-formedness of `grammar` (sec-grammar-notation-well-formedness),');
	out.push('    checked by `SvelteSyntax.checkWellFormed` and `SvelteSyntax.checkReachable`. -/');
	out.push('def certificate : Certificate where');
	out.push(`  nullable := [${nullable.flatMap((b, k) => (b ? [k] : [])).join(', ')}]`);
	out.push(`  rank := [${rank.join(', ')}]`);
	out.push(`  parent := [${parent.join(', ')}]`);
	out.push(`  depth := [${depth.join(', ')}]`);
	out.push('');
	out.push('/-- The nonterminals that appear in the node tree of `svelte-model parse`: those listed in');
	out.push('    `grammarKinds` of grammar/node-map.js (sec-grammar-notation-abstract-syntax). -/');
	out.push(`def nodeKinds : List Nat := [${nodeKinds.join(', ')}]`);
	out.push('');
	// named indices of the nonterminals, for the construction of the abstract syntax
	// (formal/lean/SvelteSyntax/Build.lean), which refers to nonterminals by name
	// `_` and `__` (sec-white-space) are not Lean identifiers: they get the names below
	const aliases = { _: 'OptionalWhiteSpace', __: 'RequiredWhiteSpace' };
	const named = rules
		.map((p, k) => [/** @type {Record<string, string>} */ (aliases)[p.name] ?? p.name, k, p.name])
		.filter(([n]) => /^[A-Z][A-Za-z0-9]*$/.test(/** @type {string} */ (n)));
	out.push('namespace NT');
	out.push('');
	out.push('/-! The index of each nonterminal whose name is a Lean identifier, by name');
	out.push('    (sec-grammar-notation-productions); `_` and `__` (sec-white-space) are');
	out.push('    `OptionalWhiteSpace` and `RequiredWhiteSpace`. -/');
	out.push('');
	for (const [n, k] of named) out.push(`@[reducible] def ${n} : Nat := ${k}`);
	out.push('');
	out.push('/-- The named indices and the names of the nonterminals, for `nt_table_ok`. -/');
	out.push(`def table : List (Nat × String) := [${named.map(([n, , name]) => `(${n}, ${JSON.stringify(name)})`).join(', ')}]`);
	out.push('');
	out.push('end NT');
	out.push('');
	out.push('end SvelteSyntax.Generated');
	return { text: out.join('\n') + '\n', problems: [] };
}

if (import.meta.url === `file://${process.argv[1]}`) {
	const check = process.argv.includes('--check');
	const target = path.join(root, LEAN_GRAMMAR_FILE);
	const { text, problems } = generateLeanGrammar();
	if (!text) {
		for (const p of problems) console.error(`error: ${p}`);
		console.error(`${LEAN_GRAMMAR_FILE} not generated: the grammar is not well formed (see node grammar/check.js).`);
		process.exit(1);
	}
	const current = fs.existsSync(target) ? fs.readFileSync(target, 'utf8') : null;
	if (check) {
		if (current !== text) {
			console.error(`${LEAN_GRAMMAR_FILE} is out of date; run \`node tools/gen-lean-grammar.js\`.`);
			process.exit(1);
		}
		console.log(`${LEAN_GRAMMAR_FILE} is up to date.`);
	} else if (current === text) {
		console.log(`${LEAN_GRAMMAR_FILE} is up to date.`);
	} else {
		fs.writeFileSync(target, text);
		console.log(`wrote ${LEAN_GRAMMAR_FILE}`);
	}
}
