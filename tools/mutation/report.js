#!/usr/bin/env node
/**
 * Summarizes the results of tools/mutation/run.js, merged with the triage of surviving mutants
 * (tools/mutation/triage.json), into tools/mutation/report.json.
 *
 *   node tools/mutation/report.js [--results <work>/results.jsonl] [--markdown]
 *
 * --markdown prints the tables of Annex G (spec/96-annex-g-test-quality) to stdout.
 *
 * triage.json maps mutant ids to `{ verdict: 'equivalent' | 'gap', requirement?, facet, note }`:
 * `equivalent` means no conforming program can observe the change (or only through an aspect this
 * document leaves implementation-defined); `gap` means the behavior is observable and specified
 * (or should be), and no test checks it. `requirement` names the requirement whose facet is not
 * tested, or is absent when no requirement covers it.
 */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { parseArgs } from 'node:util';

const HERE = import.meta.dirname;
const TRIAGE = path.join(HERE, 'triage.json');
const REPORT = path.join(HERE, 'report.json');

/**
 * @param {object} o
 * @param {string} o.results path of results.jsonl
 * @param {any} o.meta contents of results.meta.json
 * @param {Set<string>} [o.ids] restrict to these mutants (the current sample)
 */
export function writeReport({ results, meta, ids }) {
	const report = buildReport({ results, meta, ids });
	fs.writeFileSync(REPORT, JSON.stringify(report, null, '\t') + '\n');
	return report;
}

/**
 * @param {object} o
 * @param {string} o.results
 * @param {any} o.meta
 * @param {Set<string>} [o.ids]
 */
export function buildReport({ results, meta, ids }) {
	/** @type {any[]} */
	let rows = fs
		.readFileSync(results, 'utf-8')
		.split('\n')
		.filter(Boolean)
		.map((l) => JSON.parse(l));
	if (ids) rows = rows.filter((r) => ids.has(r.id));
	/** @type {Record<string, any>} */
	const triage = fs.existsSync(TRIAGE) ? JSON.parse(fs.readFileSync(TRIAGE, 'utf-8')) : {};

	/** @param {any[]} list */
	const tally = (list) => {
		const c = { mutants: list.length, killed: 0, timeout: 0, survived: 0, noCoverage: 0 };
		for (const r of list) {
			if (r.status === 'killed') c.killed++;
			else if (r.status === 'timeout') c.timeout++;
			else if (r.status === 'no-coverage') c.noCoverage++;
			else c.survived++;
		}
		const undetected = list.filter((r) => r.status === 'survived' || r.status === 'no-coverage');
		const triaged = undetected.filter((r) => triage[r.id]);
		const equivalent = triaged.filter((r) => triage[r.id].verdict === 'equivalent').length;
		const gaps = triaged.length - equivalent;
		const gap_rows = triaged.filter((r) => triage[r.id].verdict === 'gap');
		const gapsLowConfidence = gap_rows.filter((r) => triage[r.id].confidence === 'low').length;
		const gapsHarness = gap_rows.filter((r) => triage[r.id].harnessLimit).length;
		const detected = c.killed + c.timeout;
		// the share of equivalent mutants among the triaged survivors, applied to all survivors
		const est_equivalent = triaged.length ? (undetected.length * equivalent) / triaged.length : 0;
		return {
			...c,
			triaged: triaged.length,
			equivalent,
			gaps,
			gapsLowConfidence,
			gapsHarness,
			killRate: round(detected / Math.max(1, c.mutants)),
			coveredKillRate: round(detected / Math.max(1, c.mutants - c.noCoverage)),
			adjustedKillRate: round(detected / Math.max(1, c.mutants - est_equivalent))
		};
	};

	const areas = meta?.areas ?? [...new Set(rows.map((r) => r.area))];
	const by_area = areas.map((/** @type {string} */ a) => ({
		area: a,
		population: meta?.population?.[a] ?? null,
		...tally(rows.filter((r) => r.area === a))
	}));
	// population-weighted kill rate: each area's rate weighted by its share of all mutants
	const pop_total = by_area.reduce((s, a) => s + (a.population ?? 0), 0);
	const weighted = pop_total
		? round(by_area.reduce((s, a) => s + (a.mutants ? (a.killRate * (a.population ?? 0)) / pop_total : 0), 0))
		: null;

	const operators = [...new Set(rows.map((r) => r.operator))].sort();
	const by_operator = operators.map((op) => ({ operator: op, ...tally(rows.filter((r) => r.operator === op)) }));

	const survivors = rows
		.filter((r) => r.status === 'survived' || r.status === 'no-coverage')
		.sort((a, b) => a.file.localeCompare(b.file) || a.line - b.line || a.column - b.column)
		.map((r) => ({
			id: r.id,
			location: `${r.file}:${r.line}:${r.column + 1}`,
			operator: r.operator,
			original: r.original,
			replacement: r.replacement,
			status: r.status,
			coveringTests: r.covering,
			...(triage[r.id] ? { triage: triage[r.id] } : {})
		}));

	/** @type {Record<string, number>} */
	const gap_requirements = {};
	for (const s of survivors) {
		if (s.triage?.verdict === 'gap') {
			const key = s.triage.requirement ?? '(no requirement)';
			gap_requirements[key] = (gap_requirements[key] ?? 0) + 1;
		}
	}

	// tests that failed against a mutant after other tests in the same worker but passed against it
	// alone (run.js), with the number of mutants for which that happened
	/** @type {Record<string, number>} */
	const order_dependent = {};
	for (const r of rows) for (const t of r.orderDependent ?? []) order_dependent[t] = (order_dependent[t] ?? 0) + 1;

	return {
		reference: meta?.reference ?? null,
		seed: meta?.seed ?? null,
		areas,
		tests: meta?.tests ?? null,
		timeout: meta?.timeout ?? null,
		history: meta?.history ?? null,
		totals: { ...tally(rows), populationWeightedKillRate: weighted },
		byArea: by_area,
		byOperator: by_operator,
		gapsByRequirement: Object.fromEntries(Object.entries(gap_requirements).sort((a, b) => b[1] - a[1])),
		orderDependent: {
			mutants: rows.filter((r) => r.orderDependent?.length).length,
			tests: Object.fromEntries(Object.entries(order_dependent).sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0])))
		},
		survivors
	};
}

/** @param {number} x */
function round(x) {
	return Math.round(x * 1000) / 1000;
}

/** @param {any} report */
export function markdown(report) {
	const pct = (/** @type {number} */ x) => `${(x * 100).toFixed(1)}%`;
	const lines = [];
	lines.push('| Area | Mutants | Killed | Timeout | Survived | No coverage | Kill rate | Kill rate (covered) |');
	lines.push('|---|---:|---:|---:|---:|---:|---:|---:|');
	for (const a of [...report.byArea, { area: 'Total', ...report.totals }]) {
		lines.push(`| \`${a.area}\` | ${a.mutants} | ${a.killed} | ${a.timeout} | ${a.survived} | ${a.noCoverage} | ${pct(a.killRate)} | ${pct(a.coveredKillRate)} |`.replace('`Total`', '**Total**'));
	}
	lines.push('');
	lines.push('| Operator | Mutants | Detected | Survived | No coverage | Kill rate |');
	lines.push('|---|---:|---:|---:|---:|---:|');
	for (const o of report.byOperator) {
		lines.push(`| ${o.operator} | ${o.mutants} | ${o.killed + o.timeout} | ${o.survived} | ${o.noCoverage} | ${pct(o.killRate)} |`);
	}
	lines.push('');
	lines.push('| Area | Survivors triaged | Equivalent | Gaps | of which low confidence | of which unreachable in the harness |');
	lines.push('|---|---:|---:|---:|---:|---:|');
	for (const a of [...report.byArea, { area: 'Total', ...report.totals }]) {
		lines.push(`| \`${a.area}\` | ${a.triaged} | ${a.equivalent} | ${a.gaps} | ${a.gapsLowConfidence} | ${a.gapsHarness} |`.replace('`Total`', '**Total**'));
	}
	lines.push('');
	lines.push('| Location | Operator | Requirement | Facet not tested |');
	lines.push('|---|---|---|---|');
	for (const s of report.survivors) {
		if (s.triage?.verdict !== 'gap') continue;
		const req = s.triage.requirement ? `[[ref:${s.triage.requirement}]]` : 'none';
		const flags = [s.triage.confidence === 'low' ? 'low confidence' : null, s.triage.harnessLimit ? 'unreachable in the harness' : null].filter(Boolean);
		const facet = escape_md(s.triage.facet) + (flags.length ? ` (${flags.join(', ')})` : '');
		lines.push(`| \`${s.location}\` | ${s.operator} | ${req} | ${facet} |`);
	}
	return lines.join('\n');
}

/** @param {string} text */
function escape_md(text) {
	// prose of a spec page is compiled by mdsvex: braces and angle brackets only inside code
	return text.replace(/\|/g, '\\|');
}

if (process.argv[1] && path.resolve(process.argv[1]) === path.resolve(import.meta.filename)) {
	const { values } = parseArgs({
		options: {
			results: { type: 'string', default: path.join(os.tmpdir(), 'svelte-spec-mutation', 'results.jsonl') },
			markdown: { type: 'boolean', default: false }
		}
	});
	const results = path.resolve(/** @type {string} */ (values.results));
	const meta_file = results.replace(/\.jsonl$/, '') + '.meta.json';
	const meta = fs.existsSync(meta_file) ? JSON.parse(fs.readFileSync(meta_file, 'utf-8')) : null;
	const report = writeReport({ results, meta });
	if (values.markdown) console.log(markdown(report));
	else console.log(JSON.stringify(report.totals, null, 2));
}
