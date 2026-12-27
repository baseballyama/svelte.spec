#!/usr/bin/env node
/**
 * The differential test of the runes of Svelte modules (spec/93-annex-d-formal/05-static.md,
 * sec-annex-d-static-es): `svelte-model check-module-runes` over every `compile-error`,
 * `compile-warning` and `compile` test whose only source file is `main.svelte.js`, compared with
 * the expectation of the test over the codes that the command decides (those of `ECode` and the
 * rune codes of `SvelteStatic/ModRunes.lean`), as `check-module` is compared by
 * tools/lean-check-diff.js. A source text that acorn rejects is left out.
 * What `svelte-ignore` comments suppress is decided by tools/lean-check/module-warnings.js.
 *
 *   node tools/lean-check-module-runes.js [--strict] [--verbose] [--filter <substring>]
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { moduleInput, runModel, compareCodes, extraErrors, extCodes, filterWarnings } from './lean-check/es.js';
import { decideModuleWarnings } from './lean-check/module-warnings.js';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const leanDir = path.join(root, 'formal/lean');
const exe = path.join(leanDir, '.lake/build/bin/svelte-model');
const suite = path.join(root, 'tests/suite');
const args = process.argv.slice(2);
const strict = args.includes('--strict');
const verbose = args.includes('--verbose');
const filter = args.includes('--filter') ? args[args.indexOf('--filter') + 1] : null;

/** The rune codes that `moduleRuneDiags` decides (SvelteStatic/ModRunes.lean). */
export const RUNE_CODES = [
	'rune_invalid_computed_property', 'rune_renamed', 'rune_removed', 'rune_invalid_name', 'rune_missing_parentheses',
	'rune_invalid_spread', 'rune_invalid_arguments', 'rune_invalid_arguments_length', 'state_invalid_placement',
	'effect_invalid_placement', 'props_invalid_placement', 'props_id_invalid_placement', 'bindable_invalid_location',
	'host_invalid_placement', 'inspect_trace_invalid_placement'
];

async function main() {
	const C = new Set([...extCodes(leanDir), ...RUNE_CODES]);
	const rows = [];
	const walk = (d) => {
		for (const e of fs.readdirSync(d, { withFileTypes: true })) {
			const p = path.join(d, e.name);
			if (e.isDirectory()) walk(p);
			else if (e.name === 'test.js') rows.push(path.dirname(p));
		}
	};
	walk(suite);
	const items = [];
	const meta = [];
	let rejected = 0;
	for (const dir of rows.sort()) {
		const rel = path.relative(suite, dir);
		if (filter && !rel.includes(filter)) continue;
		const src = fs.readFileSync(path.join(dir, 'test.js'), 'utf8');
		const kind = /kind:\s*['"](compile-error|compile-warning|compile)['"]/.exec(src)?.[1];
		if (!kind) continue;
		const files = fs.readdirSync(dir).filter((f) => f !== 'test.js');
		if (files.length !== 1 || files[0] !== 'main.svelte.js') continue;
		const t = (await import(path.join(dir, 'test.js'))).default;
		const source = fs.readFileSync(path.join(dir, 'main.svelte.js'), 'utf8');
		try {
			items.push(await moduleInput(source));
			meta.push({ rel, kind, expectedError: t.error?.code, expectedWarnings: t.warnings, co: t.compileOptions, source });
		} catch {
			rejected++;
		}
	}
	const outs = items.length ? runModel(exe, 'check-module-runes', items, leanDir) : [];
	await decideModuleWarnings(outs.map((out, j) => ({ source: meta[j].source, out })));
	const stats = {};
	const inc = (k) => (stats[k] = (stats[k] ?? 0) + 1);
	const perCode = {};
	const disagreements = [];
	const notes = [];
	outs.forEach((o, j) => {
		const r = meta[j];
		const ds = filterWarnings(o.diagnostics ?? [], r.co);
		const d = compareCodes(r.kind, r.expectedError, r.expectedWarnings, ds, C);
		const touches = [r.expectedError, ...(r.expectedWarnings ?? []), ...ds.map((x) => x.code)].filter((c) => RUNE_CODES.includes(c));
		for (const c of new Set(touches)) (perCode[c] ??= { agree: 0, disagree: 0 })[d ? 'disagree' : 'agree']++;
		if (d) {
			inc(`${r.kind}: disagree`);
			disagreements.push({ test: r.rel, why: d });
		} else inc(`${r.kind}: agree`);
		const ex = extraErrors(r.kind, r.expectedError, ds, C);
		if (ex.length) notes.push({ test: r.rel, expected: r.expectedError, also: ex });
	});
	console.log(`Svelte module runes (svelte-model check-module-runes): ${items.length} tests (${rejected} rejected by acorn and left out)`);
	for (const [k, v] of Object.entries(stats).sort()) console.log(`  ${k}: ${v}`);
	for (const [k, v] of Object.entries(perCode).sort()) console.log(`  ${k}: ${v.agree} agree, ${v.disagree} disagree`);
	for (const n of notes) console.log('  note: ' + JSON.stringify(n).slice(0, 400));
	for (const d of disagreements) console.log('  disagreement: ' + JSON.stringify(d).slice(0, 600));
	if (verbose) console.log(JSON.stringify(outs.slice(0, 3)));
	if (strict && disagreements.length) process.exit(1);
}

if (import.meta.url === `file://${process.argv[1]}`) await main();
