#!/usr/bin/env node
/**
 * Checks the catalogue of runtime codes of the Lean models (`svelte-model runtime-catalogue`,
 * formal/lean/SvelteStatic/RowsRuntime.lean, Annex D sec-annex-d-static-rows-runtime) against the
 * six runtime tables of Annex C (spec/92-annex-c-diagnostics/02-catalogue.md): the same codes in
 * the same order, and for each code the same kind (error or warning), mode and "Defined by"
 * column. Run after `lake build`.
 *
 *   node tools/check-runtime-catalogue.js [--check]
 *
 * Exit status 1 on a difference. `--check` is accepted for tools/check-lean-tests.js and changes
 * nothing.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const EXE = path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const ANNEX_C = path.join(ROOT, 'spec/92-annex-c-diagnostics/02-catalogue.md');

/** The runtime tables of Annex C, in order, with the kind of their codes. */
const TABLES = [
	['sec-diagnostics-catalogue-client-errors', 'error'],
	['sec-diagnostics-catalogue-client-warnings', 'warning'],
	['sec-diagnostics-catalogue-server-errors', 'error'],
	['sec-diagnostics-catalogue-server-warnings', 'warning'],
	['sec-diagnostics-catalogue-shared-errors', 'error'],
	['sec-diagnostics-catalogue-shared-warnings', 'warning']
];

/** @returns {{code: string, kind: string, mode: string, definedBy: string[]}[]} */
function annexC() {
	const lines = fs.readFileSync(ANNEX_C, 'utf8').split('\n');
	/** @type {{code: string, kind: string, mode: string, definedBy: string[]}[]} */
	const rows = [];
	for (const [id, kind] of TABLES) {
		const start = lines.findIndex((l) => l.startsWith('## ') && l.includes(`{#${id}}`));
		if (start < 0) throw new Error(`no section ${id} in ${ANNEX_C}`);
		for (let i = start + 1; i < lines.length && !lines[i].startsWith('## '); i++) {
			const m = /^\| `([a-z_]+)` \| ([^|]+) \| ([^|]+) \|/.exec(lines[i]);
			if (!m) continue;
			const definedBy = [...m[3].matchAll(/\[\[ref:([^\]]+)\]\]/g)].map((x) => x[1]);
			rows.push({ code: m[1], kind, mode: m[2].trim(), definedBy });
		}
	}
	return rows;
}

function model() {
	const r = spawnSync(EXE, ['runtime-catalogue'], { input: 'null', encoding: 'utf8' });
	if (r.status !== 0) throw new Error(`svelte-model runtime-catalogue failed: ${r.stderr || r.stdout}`);
	return JSON.parse(r.stdout);
}

const expected = annexC();
const actual = model();
const errors = [];
if (expected.length !== actual.length) {
	errors.push(`Annex C has ${expected.length} runtime codes, the catalogue ${actual.length}`);
}
for (let i = 0; i < Math.max(expected.length, actual.length); i++) {
	const e = expected[i];
	const a = actual[i];
	if (!e || !a) {
		errors.push(`row ${i}: ${e ? e.code : '-'} in Annex C, ${a ? a.code : '-'} in the catalogue`);
		continue;
	}
	for (const key of ['code', 'kind', 'mode']) {
		if (e[key] !== a[key]) errors.push(`${e.code}: ${key} is ${JSON.stringify(e[key])} in Annex C, ${JSON.stringify(a[key])} in the catalogue`);
	}
	if (JSON.stringify(e.definedBy) !== JSON.stringify(a.definedBy)) {
		errors.push(`${e.code}: Defined by is ${e.definedBy.join(', ')} in Annex C, ${a.definedBy.join(', ')} in the catalogue`);
	}
}
if (errors.length) {
	for (const e of errors) console.error(e);
	process.exit(1);
}
console.log(`runtime-catalogue: ${actual.length} codes agree with Annex C`);
