#!/usr/bin/env node
/**
 * Requirement coverage checker.
 *
 *   node tools/coverage.js [--json] [--area <prefix>] [--strict] [--quiet]
 *
 * Collects from spec/**\/*.md:
 *   - clause ids: frontmatter `id` and headings with `{#id}`
 *   - requirement markers `[[req:ID]]` (outside fenced code)
 *   - references `[[ref:ID]]` (anywhere, including algorithm blocks)
 * and from tests/suite/**\/test.js the `spec` array of the `defineTest({...})` call (extracted
 * statically with acorn; the module is not executed).
 *
 * Problems:
 *   error   duplicate-id          a clause or requirement id is defined more than once
 *   error   unknown-test-ref      a test's `spec` lists an id that is not defined
 *   error   unknown-ref           `[[ref:ID]]` to an id that is not defined
 *   error   bad-test              test.js without a statically readable `spec` array
 *   strict  uncovered             a requirement that no test lists
 *   strict  test-without-req      a test whose `spec` lists no requirement id
 * Tests under directories starting with `_` (e.g. tests/suite/_examples) are excluded from the
 * id checks and from coverage.
 *
 * Exit code: 1 if there is any error-level problem, or any problem at all with --strict.
 * Always writes site/src/lib/generated/coverage.json for the site.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import * as acorn from 'acorn';
import YAML from 'yaml';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const SPEC_ROOT = path.join(ROOT, 'spec');
const SUITE_ROOT = path.join(ROOT, 'tests', 'suite');
const OUT_FILE = path.join(ROOT, 'site', 'src', 'lib', 'generated', 'coverage.json');

const { values: args } = parseArgs({
	options: {
		json: { type: 'boolean', default: false },
		area: { type: 'string' },
		strict: { type: 'boolean', default: false },
		quiet: { type: 'boolean', short: 'q', default: false },
		help: { type: 'boolean', short: 'h', default: false }
	}
});

if (args.help) {
	console.log('usage: node tools/coverage.js [--json] [--area <prefix>] [--strict] [--quiet]');
	process.exit(0);
}

/**
 * @param {string} dir
 * @param {(file: string) => boolean} accept
 * @returns {string[]} absolute paths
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

// ---- spec -----------------------------------------------------------------------------------

/**
 * @typedef {{ id: string, kind: 'clause' | 'requirement', file: string, line: number, chapter: string, clause: string | null, text?: string }} Definition
 */

/** @type {Map<string, Definition[]>} */
const definitions = new Map();
/** @type {Array<{ id: string, file: string, line: number }>} */
const refs = [];
/** @type {Map<string, { folder: string, id: string | null, title: string }>} */
const chapters = new Map();

/** @param {Definition} def */
function define(def) {
	const list = definitions.get(def.id) ?? [];
	list.push(def);
	definitions.set(def.id, list);
}

const REQ = /\[\[req:([^\]\s]+)\]\]/g;
const REF = /\[\[ref:([^\]\s]+)\]\]/g;
const HEADING = /^(#{1,6})\s+(.*?)\s*\{#([^}\s]+)\}\s*$/;

for (const file of walk(SPEC_ROOT, (f) => f.endsWith('.md'))) {
	const relative = path.relative(SPEC_ROOT, file).split(path.sep);
	const chapter = relative.length > 1 ? relative[0] : '(root)';
	const text = fs.readFileSync(file, 'utf-8').replace(/\r\n/g, '\n');
	const lines = text.split('\n');

	let body_start = 0;
	/** @type {Record<string, any>} */
	let frontmatter = {};
	if (lines[0] === '---') {
		const end = lines.indexOf('---', 1);
		if (end !== -1) {
			try {
				frontmatter = YAML.parse(lines.slice(1, end).join('\n')) ?? {};
			} catch (e) {
				console.error(`${rel(file)}: invalid frontmatter: ${/** @type {Error} */ (e).message}`);
			}
			body_start = end + 1;
		}
	}

	/** @type {string | null} */
	let clause = typeof frontmatter.id === 'string' ? frontmatter.id : null;
	if (clause) define({ id: clause, kind: 'clause', file: rel(file), line: 2, chapter, clause });

	if (path.basename(file) === 'index.md' && relative.length === 2) {
		chapters.set(chapter, {
			folder: chapter,
			id: clause,
			title: typeof frontmatter.title === 'string' ? frontmatter.title : chapter
		});
	} else if (!chapters.has(chapter)) {
		chapters.set(chapter, { folder: chapter, id: null, title: chapter });
	}

	/** @type {string | null} */
	let fence = null;
	for (let i = body_start; i < lines.length; i++) {
		const line = lines[i];
		const unquoted = line.replace(/^(\s*>\s?)+/, '');
		const fence_match = /^\s*(`{3,}|~{3,})/.exec(unquoted);

		for (const m of line.matchAll(REF)) refs.push({ id: m[1], file: rel(file), line: i + 1 });

		if (fence) {
			if (fence_match && fence_match[1][0] === fence[0] && fence_match[1].length >= fence.length) fence = null;
			continue;
		}
		if (fence_match) {
			fence = fence_match[1];
			continue;
		}

		const heading = HEADING.exec(unquoted);
		if (heading) {
			clause = heading[3];
			define({ id: clause, kind: 'clause', file: rel(file), line: i + 1, chapter, clause });
		}

		for (const m of line.matchAll(REQ)) {
			const after = line.slice(/** @type {number} */ (m.index) + m[0].length).trim();
			define({
				id: m[1],
				kind: 'requirement',
				file: rel(file),
				line: i + 1,
				chapter,
				clause,
				text: after.length > 200 ? after.slice(0, 197) + '...' : after
			});
		}
	}
}

// ---- tests ----------------------------------------------------------------------------------

/**
 * @typedef {{ id: string, file: string, spec: string[] | null, kind: string | null, example: boolean, error?: string }} TestInfo
 */

/**
 * @param {string} source
 * @returns {{ spec: string[] | null, kind: string | null, error?: string }}
 */
function extract_test(source) {
	let ast;
	try {
		ast = acorn.parse(source, { ecmaVersion: 'latest', sourceType: 'module' });
	} catch (e) {
		return { spec: null, kind: null, error: `parse error: ${/** @type {Error} */ (e).message}` };
	}

	/** @type {any} */
	let object = null;
	for (const node of ast.body) {
		if (node.type !== 'ExportDefaultDeclaration') continue;
		const decl = /** @type {any} */ (node.declaration);
		if (decl.type === 'CallExpression' && decl.arguments[0]?.type === 'ObjectExpression') {
			object = decl.arguments[0];
		} else if (decl.type === 'ObjectExpression') {
			object = decl;
		}
	}
	if (!object) return { spec: null, kind: null, error: 'no `export default defineTest({...})` found' };

	/** @param {string} name */
	const prop = (name) =>
		object.properties.find(
			(/** @type {any} */ p) =>
				p.type === 'Property' &&
				!p.computed &&
				((p.key.type === 'Identifier' && p.key.name === name) || (p.key.type === 'Literal' && p.key.value === name))
		);

	const kind_prop = prop('kind');
	const kind = kind_prop?.value.type === 'Literal' && typeof kind_prop.value.value === 'string' ? kind_prop.value.value : null;

	const spec_prop = prop('spec');
	if (!spec_prop) return { spec: null, kind, error: 'missing `spec` array' };
	if (spec_prop.value.type !== 'ArrayExpression') return { spec: null, kind, error: '`spec` must be an array literal' };
	/** @type {string[]} */
	const spec = [];
	for (const el of spec_prop.value.elements) {
		if (el?.type === 'Literal' && typeof el.value === 'string') spec.push(el.value);
		else return { spec: null, kind, error: '`spec` must contain only string literals' };
	}
	return { spec, kind };
}

/** @type {TestInfo[]} */
const tests = [];
for (const file of walk(SUITE_ROOT, (f) => path.basename(f) === 'test.js')) {
	const id = path.relative(SUITE_ROOT, path.dirname(file)).split(path.sep).join('/');
	const example = id.split('/').some((part) => part.startsWith('_'));
	const { spec, kind, error } = extract_test(fs.readFileSync(file, 'utf-8'));
	tests.push({ id, file: rel(file), spec, kind, example, error });
}

// ---- analysis -------------------------------------------------------------------------------

/** @type {Array<{ severity: 'error' | 'strict', type: string, message: string, id?: string, file?: string, line?: number, test?: string }>} */
const problems = [];

/** @param {string} id */
const kind_of = (id) => definitions.get(id)?.[0].kind;

for (const [id, defs] of definitions) {
	if (defs.length > 1) {
		problems.push({
			severity: 'error',
			type: 'duplicate-id',
			id,
			file: defs[1].file,
			line: defs[1].line,
			message: `id "${id}" is defined ${defs.length} times: ${defs.map((d) => `${d.file}:${d.line}`).join(', ')}`
		});
	}
}

for (const ref of refs) {
	if (!definitions.has(ref.id)) {
		problems.push({
			severity: 'error',
			type: 'unknown-ref',
			id: ref.id,
			file: ref.file,
			line: ref.line,
			message: `[[ref:${ref.id}]] refers to an unknown id (${ref.file}:${ref.line})`
		});
	}
}

/** @type {Map<string, string[]>} requirement id -> test ids */
const covered_by = new Map();

for (const test of tests) {
	if (test.example) continue;
	if (!test.spec) {
		problems.push({ severity: 'error', type: 'bad-test', test: test.id, file: test.file, message: `${test.id}: ${test.error}` });
		continue;
	}
	let has_requirement = false;
	for (const id of test.spec) {
		const kind = kind_of(id);
		if (!kind) {
			problems.push({
				severity: 'error',
				type: 'unknown-test-ref',
				test: test.id,
				id,
				file: test.file,
				message: `${test.id}: spec lists unknown id "${id}"`
			});
		} else if (kind === 'requirement') {
			has_requirement = true;
			const list = covered_by.get(id) ?? [];
			list.push(test.id);
			covered_by.set(id, list);
		}
	}
	if (!has_requirement) {
		problems.push({
			severity: 'strict',
			type: 'test-without-req',
			test: test.id,
			file: test.file,
			message: `${test.id}: spec lists no requirement id`
		});
	}
}

/** @type {Definition[]} */
const requirements = [];
for (const [, defs] of definitions) {
	if (defs[0].kind === 'requirement') requirements.push(defs[0]);
}

for (const req of requirements) {
	if (!covered_by.has(req.id)) {
		problems.push({
			severity: 'strict',
			type: 'uncovered',
			id: req.id,
			file: req.file,
			line: req.line,
			message: `requirement "${req.id}" has no test (${req.file}:${req.line})`
		});
	}
}

// ---- area filter ----------------------------------------------------------------------------

const area = args.area;
/** @param {{ id?: string, file?: string, test?: string }} item */
function in_area(item) {
	if (!area) return true;
	if (item.id && item.id.startsWith(area)) return true;
	if (item.test && item.test.startsWith(area)) return true;
	if (item.file) {
		const f = item.file.replace(/^spec\//, '').replace(/^tests\/suite\//, '');
		if (f.startsWith(area)) return true;
	}
	return false;
}

const shown_problems = problems.filter(in_area);

// ---- per chapter summary --------------------------------------------------------------------

/** @type {Array<{ folder: string, id: string | null, title: string, requirements: number, covered: number, tests: number }>} */
const chapter_rows = [];
for (const [folder, info] of [...chapters].sort(([a], [b]) => a.localeCompare(b))) {
	const reqs = requirements.filter((r) => r.chapter === folder);
	const covered = reqs.filter((r) => covered_by.has(r.id)).length;
	const prefix = folder.replace(/^(\d+)-.*$/, '$1-');
	const tests_in_area = tests.filter((t) => !t.example && t.id.startsWith(prefix)).length;
	chapter_rows.push({ ...info, requirements: reqs.length, covered, tests: tests_in_area });
}

const total_covered = requirements.filter((r) => covered_by.has(r.id)).length;
const report = {
	totals: {
		requirements: requirements.length,
		covered: total_covered,
		clauses: [...definitions.values()].filter((d) => d[0].kind === 'clause').length,
		tests: tests.filter((t) => !t.example).length,
		errors: problems.filter((p) => p.severity === 'error').length,
		warnings: problems.filter((p) => p.severity === 'strict').length
	},
	chapters: chapter_rows,
	requirements: Object.fromEntries(
		requirements.map((r) => [
			r.id,
			{ file: r.file, line: r.line, chapter: r.chapter, clause: r.clause, tests: covered_by.get(r.id) ?? [] }
		])
	),
	tests: Object.fromEntries(tests.filter((t) => !t.example).map((t) => [t.id, { kind: t.kind, spec: t.spec ?? [] }])),
	problems
};

fs.mkdirSync(path.dirname(OUT_FILE), { recursive: true });
fs.writeFileSync(OUT_FILE, JSON.stringify(report, null, '\t') + '\n');

// ---- output ---------------------------------------------------------------------------------

if (args.json) {
	console.log(JSON.stringify({ ...report, problems: shown_problems }, null, 2));
} else {
	const errors = shown_problems.filter((p) => p.severity === 'error');
	const strict = shown_problems.filter((p) => p.severity === 'strict');

	if (!args.quiet) {
		const pct = (/** @type {number} */ a, /** @type {number} */ b) => (b === 0 ? '   -' : `${Math.floor((a / b) * 100)}%`.padStart(4));
		const rows = chapter_rows.filter((r) => !area || r.folder.startsWith(area) || area.includes('.'));
		const w = Math.max(7, ...rows.map((r) => r.folder.length));
		console.log(`${'chapter'.padEnd(w)}  reqs  covered      tests`);
		for (const r of rows) {
			console.log(
				`${r.folder.padEnd(w)}  ${String(r.requirements).padStart(4)}  ${String(r.covered).padStart(4)} ${pct(r.covered, r.requirements)}  ${String(r.tests).padStart(5)}`
			);
		}
		console.log(
			`${'total'.padEnd(w)}  ${String(requirements.length).padStart(4)}  ${String(total_covered).padStart(4)} ${pct(total_covered, requirements.length)}  ${String(report.totals.tests).padStart(5)}\n`
		);
	}

	/** @param {string} title @param {typeof shown_problems} list */
	const print = (title, list) => {
		if (list.length === 0) return;
		console.log(`${title} (${list.length}):`);
		const by_type = Map.groupBy(list, (p) => p.type);
		for (const [type, items] of by_type) {
			console.log(`  ${type} (${items.length})`);
			for (const p of items) console.log(`    ${p.message}`);
		}
		console.log('');
	};
	print('errors', errors);
	print(args.strict ? 'errors (--strict)' : 'warnings (fail with --strict)', strict);

	console.log(
		`${errors.length} errors, ${strict.length} ${args.strict ? 'strict errors' : 'warnings'}; coverage written to ${rel(OUT_FILE)}`
	);
}

const failing = shown_problems.some((p) => p.severity === 'error' || (args.strict && p.severity === 'strict'));
process.exit(failing ? 1 : 0);
