#!/usr/bin/env node
/**
 * Prints surviving mutants with their source context, for triage (tools/mutation/triage.json).
 *
 *   node tools/mutation/show.js [--results <work>/results.jsonl] [--sample N] [--seed S]
 *                               [--untriaged] [--context L] [id...]
 *
 * Without ids, prints the survivors (status survived or no-coverage) of the results; --sample
 * picks N of them at random (seeded, stable as results are added), --untriaged leaves out those
 * that triage.json already decides. Each entry shows the lines around the mutated code of the
 * reference package, the change, and the number of tests that execute it.
 */
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { parseArgs } from 'node:util';
import { REFERENCE_PKG } from './slot.js';

const { values: args, positionals: ids } = parseArgs({
	allowPositionals: true,
	options: {
		results: { type: 'string', default: path.join(os.tmpdir(), 'svelte-spec-mutation', 'results.jsonl') },
		sample: { type: 'string' },
		seed: { type: 'string', default: '1' },
		untriaged: { type: 'boolean', default: false },
		context: { type: 'string', default: '4' },
		'ids-only': { type: 'boolean', default: false }
	}
});

const rows = fs
	.readFileSync(path.resolve(/** @type {string} */ (args.results)), 'utf-8')
	.split('\n')
	.filter(Boolean)
	.map((l) => JSON.parse(l));
const triage_file = path.join(import.meta.dirname, 'triage.json');
/** @type {Record<string, any>} */
const triage = fs.existsSync(triage_file) ? JSON.parse(fs.readFileSync(triage_file, 'utf-8')) : {};

let list = ids.length
	? rows.filter((r) => ids.includes(r.id))
	: rows.filter((r) => r.status === 'survived' || r.status === 'no-coverage');
if (args.sample) {
	// the N survivors with the smallest hash of seed and id: a uniform sample that stays the same
	// as more results come in (a survivor added later only displaces ones with a larger hash)
	const rank = (/** @type {any} */ r) => crypto.createHash('sha1').update(`${args.seed}\0${r.id}`).digest('hex');
	list = list
		.map((r) => ({ r, k: rank(r) }))
		.sort((a, b) => (a.k < b.k ? -1 : 1))
		.slice(0, Number(args.sample))
		.map((x) => x.r)
		.sort((x, y) => x.id.localeCompare(y.id, undefined, { numeric: true }));
}

if (args.untriaged) list = list.filter((r) => !triage[r.id]);

const context = Number(args.context);
for (const r of list) {
	if (args['ids-only']) {
		console.log(r.id);
		continue;
	}
	const lines = fs.readFileSync(path.join(REFERENCE_PKG, r.file), 'utf-8').split('\n');
	const from = Math.max(0, r.line - 1 - context);
	const to = Math.min(lines.length, r.line + context);
	console.log(`=== ${r.id}  [${r.status}, ${r.covering} tests]`);
	console.log(`    ${JSON.stringify(r.original)} -> ${JSON.stringify(r.replacement)}`);
	for (let i = from; i < to; i++) console.log(`${i + 1 === r.line ? '>' : ' '}${String(i + 1).padStart(5)} ${lines[i]}`);
	if (triage[r.id]) console.log(`    triage: ${JSON.stringify(triage[r.id])}`);
}
