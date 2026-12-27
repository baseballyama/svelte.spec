#!/usr/bin/env node
/**
 * Formal coverage of requirements (Annex D, sec-annex-d-requirement-map).
 *
 *   node tools/check-formal-reqs.js [--strict] [--lean] [--chapter <folder>] [--list <kind>] [--json]
 *
 * Every requirement `[[req:ID]]` of the specification must have an entry in
 * formal/reqmap/<chapter folder>.json:
 *
 *   "<ID>": { "kind": "proved",      "theorems": ["Full.Lean.name", ...], "note": "..." }
 *   "<ID>": { "kind": "executable",  "defs": ["Full.Lean.name", ...], "tests": ["90-formal-..."], "note": "..." }
 *   "<ID>": { "kind": "external",    "standard": "ECMA-262" | "HTML" | "DOM" | "CSS" | "URL" | ..., "note": "..." }
 *   "<ID>": { "kind": "impl-defined", "ref": "<clause id in Annex E or the chapter>", "note": "..." }
 *   "<ID>": { "kind": "undefined",   "ref": "<clause id>", "note": "..." }
 *
 * - proved: the named theorems, together, state the requirement (not a restatement by `rfl`);
 *   their names must exist (checked with --lean by elaborating `#check @name` for each).
 * - executable: the requirement is defined by the named Lean definitions, which the listed
 *   generated test directories check against the reference; no theorem states it yet.
 * - external: the requirement only delegates to another standard, which the models take as an
 *   oracle parameter.
 * - impl-defined / undefined: the requirement leaves the behavior to the implementation or
 *   undefined, as the referenced clause says.
 *
 * Problems (errors): unknown requirement in a map, bad entry, unknown clause id, missing Lean
 * name (with --lean). With --strict, a requirement without an entry, and an `executable` entry,
 * are errors too. The summary prints the count of each kind per chapter.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const MAP_DIR = path.join(ROOT, 'formal', 'reqmap');
const LEAN_DIR = path.join(ROOT, 'formal', 'lean');
const COVERAGE = path.join(ROOT, 'site', 'src', 'lib', 'generated', 'coverage.json');
const KINDS = ['proved', 'executable', 'external', 'impl-defined', 'undefined'];
const LIBS = ['SvelteReactivity', 'SvelteCore', 'SvelteSyntax', 'SvelteStatic', 'SvelteRender', 'SvelteSSR', 'SvelteAsync', 'SvelteStyle', 'SvelteStdlib', 'SvelteLegacy', 'SvelteElements'];

const { values: args } = parseArgs({
	options: {
		strict: { type: 'boolean', default: false },
		lean: { type: 'boolean', default: false },
		chapter: { type: 'string' },
		list: { type: 'string' },
		json: { type: 'boolean', default: false }
	}
});

execFileSync(process.execPath, [path.join(ROOT, 'tools', 'coverage.js'), '--quiet'], { stdio: ['ignore', 'ignore', 'inherit'] });
const coverage = JSON.parse(fs.readFileSync(COVERAGE, 'utf8'));
const requirements = coverage.requirements;

/** clause ids, for `ref` */
const clauseIds = new Set();
(function walk(dir) {
	for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
		const p = path.join(dir, e.name);
		if (e.isDirectory()) walk(p);
		else if (e.name.endsWith('.md')) {
			const text = fs.readFileSync(p, 'utf8');
			for (const m of text.matchAll(/\{#([A-Za-z0-9._-]+)\}/g)) clauseIds.add(m[1]);
			const fm = /^---\n([\s\S]*?)\n---/.exec(text);
			if (fm) for (const m of fm[1].matchAll(/^id:\s*['"]?([A-Za-z0-9._-]+)/gm)) clauseIds.add(m[1]);
		}
	}
})(path.join(ROOT, 'spec'));
for (const id of Object.keys(requirements)) clauseIds.add(id);

/** @type {string[]} */
const errors = [];
/** @type {Map<string, any>} */
const entries = new Map();
if (fs.existsSync(MAP_DIR)) {
	for (const f of fs.readdirSync(MAP_DIR).filter((f) => f.endsWith('.json')).sort()) {
		const folder = f.slice(0, -5);
		let data;
		try {
			data = JSON.parse(fs.readFileSync(path.join(MAP_DIR, f), 'utf8'));
		} catch (e) {
			errors.push(`${f}: invalid JSON: ${e.message}`);
			continue;
		}
		for (const [id, entry] of Object.entries(data)) {
			const where = `${f}: ${id}`;
			const req = requirements[id];
			if (!req) { errors.push(`${where}: not a requirement`); continue; }
			if (req.chapter !== folder) errors.push(`${where}: belongs to ${req.chapter}.json`);
			if (entries.has(id)) { errors.push(`${where}: duplicate entry`); continue; }
			if (!entry || !KINDS.includes(entry.kind)) { errors.push(`${where}: kind must be one of ${KINDS.join(', ')}`); continue; }
			const names = (k) => Array.isArray(entry[k]) && entry[k].length > 0 && entry[k].every((n) => typeof n === 'string' && /^[A-Za-z_][\w.'!?]*$/u.test(n));
			if (entry.kind === 'proved' && !names('theorems')) errors.push(`${where}: proved needs a non-empty theorems array of Lean names`);
			if (entry.kind === 'executable') {
				if (!names('defs')) errors.push(`${where}: executable needs a non-empty defs array of Lean names`);
				if (!Array.isArray(entry.tests) || entry.tests.length === 0) errors.push(`${where}: executable needs generated test directories`);
				else for (const t of entry.tests) if (!fs.existsSync(path.join(ROOT, 'tests', 'suite', t))) errors.push(`${where}: no test directory tests/suite/${t}`);
			}
			if (entry.kind === 'external' && (typeof entry.standard !== 'string' || !entry.standard)) errors.push(`${where}: external needs a standard`);
			if ((entry.kind === 'impl-defined' || entry.kind === 'undefined') && !clauseIds.has(entry.ref)) errors.push(`${where}: ref ${entry.ref} is not a clause id`);
			if (typeof entry.note !== 'string' || !entry.note.trim()) errors.push(`${where}: a note is required`);
			entries.set(id, entry);
		}
	}
}

if (args.lean) {
	const names = new Set();
	for (const e of entries.values()) for (const n of [...(e.theorems ?? []), ...(e.defs ?? [])]) names.add(n);
	// `Main` imports the modules that no library root can import (they use several libraries)
	const roots = [...LIBS, 'Main'];
	const file = path.join(LEAN_DIR, `.reqmap-check-${process.pid}.lean`);
	const sorted = [...names].sort();
	fs.writeFileSync(file, roots.map((l) => `import ${l}\n`).join('') + sorted.map((n) => `#check @${n}\n`).join(''));
	try {
		execFileSync('lake', ['env', 'lean', file], { cwd: LEAN_DIR, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 1 << 28 });
	} catch (e) {
		const out = String(e.stdout ?? '') + String(e.stderr ?? '');
		const bad = new Set();
		for (const m of out.matchAll(/\.reqmap-check-\d+\.lean:(\d+):\d+: error/g)) bad.add(sorted[Number(m[1]) - roots.length - 1]);
		if (bad.size === 0) errors.push(`lean: ${out.slice(0, 2000)}`);
		for (const n of bad) errors.push(`lean: unknown name ${n}`);
	} finally {
		fs.rmSync(file, { force: true });
	}
}

/** summary */
const byChapter = new Map();
const missing = [];
for (const [id, req] of Object.entries(requirements)) {
	if (args.chapter && req.chapter !== args.chapter) continue;
	const row = byChapter.get(req.chapter) ?? { total: 0, unmapped: 0, ...Object.fromEntries(KINDS.map((k) => [k, 0])) };
	row.total++;
	const e = entries.get(id);
	if (e) row[e.kind]++;
	else { row.unmapped++; missing.push(id); }
	byChapter.set(req.chapter, row);
	if (args.list && ((args.list === 'unmapped' && !e) || e?.kind === args.list)) console.log(id);
}
if (args.strict) {
	for (const id of missing) errors.push(`unmapped: ${id}`);
	for (const [id, e] of entries) if (e.kind === 'executable') errors.push(`executable only: ${id}`);
}

if (args.json) console.log(JSON.stringify(Object.fromEntries(byChapter), null, 1));
else if (!args.list) {
	const cols = ['total', ...KINDS, 'unmapped'];
	console.log(['chapter'.padEnd(36), ...cols.map((c) => c.padStart(13))].join(''));
	const tot = Object.fromEntries(cols.map((c) => [c, 0]));
	for (const [ch, row] of [...byChapter].sort()) {
		console.log([ch.padEnd(36), ...cols.map((c) => String(row[c]).padStart(13))].join(''));
		for (const c of cols) tot[c] += row[c];
	}
	console.log(['total'.padEnd(36), ...cols.map((c) => String(tot[c]).padStart(13))].join(''));
}
for (const e of errors.slice(0, 200)) console.error(`error: ${e}`);
if (errors.length > 200) console.error(`... and ${errors.length - 200} more`);
console.error(`${errors.length} errors`);
process.exit(errors.length ? 1 : 0);
