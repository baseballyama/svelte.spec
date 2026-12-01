#!/usr/bin/env node
/**
 * Diagnostics coverage checker.
 *
 *   node tools/check-diagnostics.js [--json] [--all] [--generated] [--svelte <path>]
 *
 * --generated ignores the messages directory and reads only the generated modules (what CI does).
 *
 * Reads every diagnostic code of the reference implementation from
 * `<svelte>/messages/<category>/*.md` (each `## code` heading is one code). The messages directory
 * exists only in the Svelte monorepo, so it is looked up in --svelte, node_modules/svelte and
 * ../svelte/packages/svelte (a checkout of the reference at the pinned version). The published
 * package (node_modules/svelte, the pinned version) instead ships the modules generated from those
 * files (`src/compiler/errors.js`, `src/internal/client/warnings.js`, ...), with one exported function
 * per code; they are used when no messages directory exists (as in CI), and when both exist the two
 * sets of codes must be equal.
 *
 * For each code it determines:
 *   - spec: the clauses that mention the code in code font (`` `code` ``, outside fenced code
 *     blocks), excluding the generated catalogue (spec/92-annex-c-diagnostics/02-catalogue.md) and
 *     Annexes E (spec/94-annex-e-implementation-defined) and F (spec/95-annex-f-reference-defects),
 *     which do not define conditions;
 *   - tests: the tests whose `defineTest({...})` call expects the code, statically: `error.code`,
 *     `warnings`, `runtimeError` and `runtimeWarnings` (string, array, or per-mode object).
 *
 * Codes listed in tools/diagnostics-exempt.json (`{ "<code>": { "category": ..., "reason": ... } }`)
 * are not required to be tested; they must still be specified. The categories are `unreachable`
 * (the reference never emits the code), `internal` (only raised when an internal consistency check
 * of the implementation fails), `host` (depends on a host facility the harness host always has) and
 * `harness` (reachable, but not expressible as a conformance test). An exempt code that is tested,
 * an exemption for a code that does not exist, or an entry without a known category and a reason
 * is an error (stale or malformed entry).
 *
 * It also checks that every code has a row in the catalogue (a table row starting with `` | `code` | ``)
 * and that the catalogue has no row for an unknown code.
 *
 * Exit code 1 when any code is unspecified, untested (and not exempt) or not catalogued, or an
 * exemption or catalogue row is stale.
 * --all prints every code with its clauses and tests; default prints only problems and counts.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import * as acorn from 'acorn';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const SPEC_ROOT = path.join(ROOT, 'spec');
const SUITE_ROOT = path.join(ROOT, 'tests', 'suite');
const CATALOGUE = path.join(SPEC_ROOT, '92-annex-c-diagnostics', '02-catalogue.md');
const ANNEX_E = path.join(SPEC_ROOT, '94-annex-e-implementation-defined');
const ANNEX_F = path.join(SPEC_ROOT, '95-annex-f-reference-defects');
const EXEMPT_FILE = path.join(ROOT, 'tools', 'diagnostics-exempt.json');

const { values: args } = parseArgs({
	options: {
		json: { type: 'boolean', default: false },
		all: { type: 'boolean', default: false },
		svelte: { type: 'string' },
		generated: { type: 'boolean', default: false },
		help: { type: 'boolean', short: 'h', default: false }
	}
});

if (args.help) {
	console.log('usage: node tools/check-diagnostics.js [--json] [--all] [--generated] [--svelte <package dir>]');
	process.exit(0);
}

/**
 * @param {string} dir
 * @param {(file: string) => boolean} accept
 * @returns {string[]}
 */
function walk(dir, accept) {
	/** @type {string[]} */
	const out = [];
	if (!fs.existsSync(dir)) return out;
	for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
		if (entry.name.startsWith('.') || entry.name === 'node_modules') continue;
		const abs = path.join(dir, entry.name);
		if (entry.isDirectory()) out.push(...walk(abs, accept));
		else if (accept(abs)) out.push(abs);
	}
	return out.sort();
}

/** @param {string} abs */
const rel = (abs) => path.relative(ROOT, abs).split(path.sep).join('/');

// ---- codes ----------------------------------------------------------------------------------

/** Generated message modules of the package, per category (`export function <code>(`). */
const GENERATED = {
	'compile-errors': 'src/compiler/errors.js',
	'compile-warnings': 'src/compiler/warnings.js',
	'client-errors': 'src/internal/client/errors.js',
	'client-warnings': 'src/internal/client/warnings.js',
	'server-errors': 'src/internal/server/errors.js',
	'server-warnings': 'src/internal/server/warnings.js',
	'shared-errors': 'src/internal/shared/errors.js',
	'shared-warnings': 'src/internal/shared/warnings.js'
};

const PINNED = path.join(ROOT, 'node_modules', 'svelte');
const MONOREPO = path.resolve(ROOT, '..', 'svelte', 'packages', 'svelte');
const messages_pkg = args.generated ? undefined : [args.svelte ? path.resolve(args.svelte) : null, PINNED, MONOREPO].find(
	(p) => p && fs.existsSync(path.join(p, 'messages'))
);
const generated_pkg = [args.svelte ? path.resolve(args.svelte) : null, PINNED].find(
	(p) => p && Object.values(GENERATED).every((f) => fs.existsSync(path.join(p, f)))
);

/** @type {Map<string, { code: string, category: string, file: string }>} key: `${category}:${code}` */
const codes = new Map();
/** @type {string} */
let SOURCE;

if (messages_pkg) {
	const dir_root = path.join(messages_pkg, 'messages');
	SOURCE = dir_root;
	for (const category of fs.readdirSync(dir_root).sort()) {
		const dir = path.join(dir_root, category);
		if (!fs.statSync(dir).isDirectory()) continue;
		for (const file of fs.readdirSync(dir).sort()) {
			if (!file.endsWith('.md')) continue;
			const text = fs.readFileSync(path.join(dir, file), 'utf-8');
			for (const m of text.matchAll(/^## ([a-z_][a-z0-9_]*)\s*$/gm)) {
				codes.set(`${category}:${m[1]}`, { code: m[1], category, file: `${category}/${file}` });
			}
		}
	}
}

if (generated_pkg) {
	/** @type {Set<string>} */
	const generated = new Set();
	for (const [category, file] of Object.entries(GENERATED)) {
		const text = fs.readFileSync(path.join(generated_pkg, file), 'utf-8');
		for (const m of text.matchAll(/^export function ([a-z_][a-z0-9_]*)\(/gm)) generated.add(`${category}:${m[1]}`);
	}
	if (!messages_pkg) {
		SOURCE = generated_pkg;
		for (const key of generated) {
			const [category, code] = key.split(':');
			codes.set(key, { code, category, file: GENERATED[/** @type {keyof typeof GENERATED} */ (category)] });
		}
	} else {
		// the messages directory and the generated modules must agree
		const missing = [...generated].filter((k) => !codes.has(k));
		const extra = [...codes.keys()].filter((k) => !generated.has(k));
		if (missing.length || extra.length) {
			console.error(
				`check-diagnostics: ${SOURCE} and the generated modules of ${generated_pkg} disagree` +
					(missing.length ? `; only in the modules: ${missing.join(', ')}` : '') +
					(extra.length ? `; only in messages: ${extra.join(', ')}` : '')
			);
			process.exit(2);
		}
	}
}

if (codes.size === 0) {
	console.error(
		'check-diagnostics: no diagnostic codes found: neither a messages directory nor the generated message modules exist; pass --svelte <svelte package dir>'
	);
	process.exit(2);
}

// ---- spec -----------------------------------------------------------------------------------

/** @type {Map<string, Set<string>>} code -> clause ids (frontmatter id of the file) */
const spec_mentions = new Map();
const CODE_SPAN = /`([a-z_][a-z0-9_]*)`/g;

for (const file of walk(SPEC_ROOT, (f) => f.endsWith('.md'))) {
	// the catalogue only lists codes, Annex E only lists implementation-defined aspects, and
	// Annex F only lists defects of the reference implementation
	if (file === CATALOGUE || [ANNEX_E, ANNEX_F].some((dir) => file.startsWith(dir + path.sep))) continue;
	const text = fs.readFileSync(file, 'utf-8').replace(/\r\n/g, '\n');
	const id = /^---\n[\s\S]*?^id:\s*(\S+)/m.exec(text)?.[1] ?? rel(file);
	let fenced = false;
	for (const line of text.split('\n')) {
		if (/^\s*(```|~~~)/.test(line)) {
			fenced = !fenced;
			continue;
		}
		if (fenced) continue;
		for (const m of line.matchAll(CODE_SPAN)) {
			const set = spec_mentions.get(m[1]) ?? new Set();
			set.add(id);
			spec_mentions.set(m[1], set);
		}
	}
}

// ---- tests ----------------------------------------------------------------------------------

/** @type {Map<string, Set<string>>} code -> test ids */
const test_mentions = new Map();
/** @type {string[]} */
const bad_tests = [];

/**
 * @param {any} node
 * @param {(s: string) => void} add
 */
function strings(node, add) {
	if (!node) return;
	if (node.type === 'Literal' && typeof node.value === 'string') add(node.value);
	else if (node.type === 'TemplateLiteral' && node.expressions.length === 0)
		add(node.quasis[0].value.cooked);
	else if (node.type === 'ArrayExpression') for (const e of node.elements) strings(e, add);
	else if (node.type === 'ObjectExpression')
		for (const p of node.properties) if (p.type === 'Property') strings(p.value, add);
}

/** @param {any} prop */
const key_name = (prop) =>
	prop.type === 'Property' && !prop.computed
		? prop.key.type === 'Identifier'
			? prop.key.name
			: prop.key.value
		: undefined;

for (const file of walk(SUITE_ROOT, (f) => path.basename(f) === 'test.js')) {
	const test_id = rel(path.dirname(file)).replace(/^tests\/suite\//, '');
	if (test_id.split('/').some((s) => s.startsWith('_'))) continue;
	let ast;
	try {
		ast = acorn.parse(fs.readFileSync(file, 'utf-8'), { ecmaVersion: 'latest', sourceType: 'module' });
	} catch {
		bad_tests.push(test_id);
		continue;
	}
	const decl = ast.body.find((n) => n.type === 'ExportDefaultDeclaration');
	/** @type {any} */
	let call = decl?.declaration;
	if (call?.type !== 'CallExpression' || call.arguments[0]?.type !== 'ObjectExpression') {
		bad_tests.push(test_id);
		continue;
	}
	/** @param {string} s */
	const add = (s) => {
		const set = test_mentions.get(s) ?? new Set();
		set.add(test_id);
		test_mentions.set(s, set);
	};
	for (const prop of call.arguments[0].properties) {
		const name = key_name(prop);
		if (name === 'warnings' || name === 'runtimeWarnings' || name === 'runtimeError') {
			strings(prop.value, add);
		} else if (name === 'error' && prop.value.type === 'ObjectExpression') {
			for (const p of prop.value.properties) if (key_name(p) === 'code') strings(p.value, add);
		}
	}
}

// ---- exemptions -----------------------------------------------------------------------------

const CATEGORIES = ['unreachable', 'internal', 'host', 'harness'];
/** @type {Record<string, { category: string, reason: string }>} */
const exempt = fs.existsSync(EXEMPT_FILE) ? JSON.parse(fs.readFileSync(EXEMPT_FILE, 'utf-8')) : {};
delete exempt.$comment;

// ---- catalogue ------------------------------------------------------------------------------

/** @type {Set<string>} codes listed as rows of the catalogue tables */
const catalogued = new Set();
if (fs.existsSync(CATALOGUE)) {
	for (const m of fs.readFileSync(CATALOGUE, 'utf-8').matchAll(/^\| `([a-z_][a-z0-9_]*)` \|/gm)) catalogued.add(m[1]);
}

// ---- report ---------------------------------------------------------------------------------

const all_codes = new Set([...codes.values()].map((c) => c.code));

/** @type {Array<{ code: string, category: string, spec: string[], tests: string[], exempt: string | null, problems: string[] }>} exempt is the exemption category */
const rows = [];
for (const { code, category } of codes.values()) {
	const spec = [...(spec_mentions.get(code) ?? [])].sort();
	const tests = [...(test_mentions.get(code) ?? [])].sort();
	/** @type {string[]} */
	const problems = [];
	if (spec.length === 0) problems.push('unspecified');
	if (tests.length === 0 && !exempt[code]) problems.push('untested');
	if (tests.length > 0 && exempt[code]) problems.push('exempt-but-tested');
	if (!catalogued.has(code)) problems.push('not-in-catalogue');
	rows.push({ code, category, spec, tests, exempt: exempt[code]?.category ?? null, problems });
}
/** @type {string[]} */
const stale = Object.keys(exempt).filter((c) => !all_codes.has(c));
for (const c of catalogued) if (!all_codes.has(c)) stale.push(`${c} (catalogue row for an unknown code)`);
for (const [c, entry] of Object.entries(exempt)) {
	if (!CATEGORIES.includes(entry?.category)) stale.push(`${c} (category must be one of ${CATEGORIES.join(', ')})`);
	if (typeof entry?.reason !== 'string' || entry.reason.length < 20) stale.push(`${c} (reason missing or too short)`);
}

const failing = rows.filter((r) => r.problems.length > 0);

if (args.json) {
	console.log(JSON.stringify({ source: SOURCE, rows, stale, bad_tests }, null, '\t'));
} else {
	/** @type {Record<string, { total: number, specified: number, tested: number, exempt: number }>} */
	const by_category = {};
	for (const r of rows) {
		const c = (by_category[r.category] ??= { total: 0, specified: 0, tested: 0, exempt: 0 });
		c.total++;
		if (r.spec.length) c.specified++;
		if (r.tests.length) c.tested++;
		if (r.exempt) c.exempt++;
	}
	if (args.all) {
		for (const r of rows) {
			console.log(
				`${r.category.padEnd(18)} ${r.code.padEnd(48)} spec: ${r.spec.join(', ') || '-'}  tests: ${r.tests.length}${r.exempt ? ` (exempt: ${r.exempt})` : ''}`
			);
		}
		console.log('');
	}
	for (const r of failing) {
		console.log(`${r.problems.join(', ').padEnd(24)} ${r.category}/${r.code}`);
	}
	for (const r of rows) if (r.exempt) console.log(`exempt (${r.exempt})`.padEnd(25) + `${r.category}/${r.code}`);
	for (const s of stale) console.log(`bad exemption           ${s}`);
	for (const t of bad_tests) console.log(`unreadable test.js      ${t}`);
	console.log('');
	console.log('category           codes  specified  tested  exempt');
	for (const [cat, c] of Object.entries(by_category)) {
		console.log(
			`${cat.padEnd(18)} ${String(c.total).padStart(5)}  ${String(c.specified).padStart(9)}  ${String(c.tested).padStart(6)}  ${String(c.exempt).padStart(6)}`
		);
	}
	console.log(
		failing.length || stale.length
			? `\n${failing.length} code(s) with problems, ${stale.length} bad exemption(s)`
			: '\nevery diagnostic code is specified and tested (or exempt)'
	);
}

process.exitCode = failing.length || stale.length ? 1 : 0;
