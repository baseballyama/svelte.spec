/**
 * Differential test of the Lean static semantics (formal/lean/SvelteStatic, `svelte-model check`)
 * against the conformance suite: for every `compile-error` and `compile-warning` test (and, as a
 * control, every `compile` test) whose source is within the formalized subset, compares the
 * diagnostic codes of the model with those the test expects, restricted to the codes the model
 * decides. See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-differential).
 *
 *   node tools/lean-check-diff.js [--filter substring] [--json out.json] [--verbose]
 *
 * Front end: the Lean parser (SvelteSyntax) does not provide `parse` yet, so the abstract syntax
 * is built from `svelte/compiler` `parse` (modern AST) by tools/lean-check/convert.js. The model
 * runs as `formal/lean/.lake/build/bin/svelte-model check` when that executable provides `check`,
 * and otherwise through `lake env lean --run tools/lean-check/run.lean` (same input and output).
 *
 * The formalized subset: a test whose only component or module file is `main.svelte`, whose
 * compile options are among those the model reads (or that do not affect the decided codes), and
 * whose source the reference parser accepts and the converter supports. A source that the
 * reference parser rejects with `svelte_meta_duplicate`, `svelte_meta_invalid_placement` or
 * `svelte_meta_invalid_content` (codes the model decides, but that the reference raises while
 * parsing) is converted through placeholder elements (`metaPlaceholderSource` of convert.js).
 *
 * Comparison (order-independent: the specification does not order early errors): a
 * `compile-error` test with a decided code agrees when `check` reports that code among its
 * errors; the other decided errors that `check` reports for it are listed (`--verbose`) as
 * "additional errors". The run also prints what a model that reports nothing would score.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync, spawnSync } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert, metaPlaceholderSource, Unsupported } from './lean-check/convert.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const SUITE = path.join(ROOT, 'tests/suite');
const LEAN = path.join(ROOT, 'formal/lean');

const args = process.argv.slice(2);
const flag = (n) => args.includes(n);
const opt = (n) => (args.includes(n) ? args[args.indexOf(n) + 1] : undefined);
const filter = opt('--filter');

/** The codes the model decides: the constructors of `SvelteStatic.Code`. */
function decidedCodes() {
	const src = fs.readFileSync(path.join(LEAN, 'SvelteStatic/Diagnostic.lean'), 'utf8');
	const body = src.slice(src.indexOf('inductive Code where'), src.indexOf('deriving', src.indexOf('inductive Code where')));
	return new Set([...body.matchAll(/\|\s*([a-z][a-z0-9_]*)/g)].map((m) => m[1]));
}

/** The codes that the reference parser raises before there is an AST, and the model decides. */
const META_CODES = new Set(['svelte_meta_duplicate', 'svelte_meta_invalid_placement', 'svelte_meta_invalid_content']);

/** Compile options the model reads, and options that do not affect the decided codes. */
const OPTIONS_OK = new Set(['runes', 'customElement', 'experimental', 'dev', 'css', 'generate', 'discloseVersion', 'filename', 'namespace', 'hmr', 'cssHash', 'preserveComments', 'preserveWhitespace', 'fragments']);

function listTests() {
	const out = [];
	const walk = (d) => {
		for (const e of fs.readdirSync(d, { withFileTypes: true })) {
			const p = path.join(d, e.name);
			if (e.isDirectory()) walk(p);
			else if (e.name === 'test.js') out.push(path.dirname(p));
		}
	};
	walk(SUITE);
	return out.sort();
}

function modelCommand() {
	const exe = path.join(LEAN, '.lake/build/bin/svelte-model');
	if (fs.existsSync(exe) && !flag('--interpret')) {
		try {
			const cmds = JSON.parse(execFileSync(exe, ['commands'], { encoding: 'utf8' }));
			if (cmds.some((c) => c.name === 'check' && c.implemented)) return { cmd: exe, args: ['check'], how: 'svelte-model check' };
		} catch {}
	}
	const elan = path.join(ROOT, '.tools/elan');
	const lake = fs.existsSync(path.join(elan, 'bin/lake')) ? path.join(elan, 'bin/lake') : 'lake';
	if (lake !== 'lake') {
		process.env.ELAN_HOME = elan;
		process.env.PATH = `${path.join(elan, 'bin')}:${process.env.PATH}`;
	}
	return { cmd: lake, args: ['env', 'lean', '--run', path.join(ROOT, 'tools/lean-check/run.lean')], how: 'lake env lean --run tools/lean-check/run.lean' };
}

async function main() {
	const C = decidedCodes();
	const rows = [];
	const outside = {};
	const out = (why) => (outside[why] = (outside[why] ?? 0) + 1);
	let viaPlaceholders = 0;
	for (const dir of listTests()) {
		const rel = path.relative(SUITE, dir);
		if (filter && !rel.includes(filter)) continue;
		const src = fs.readFileSync(path.join(dir, 'test.js'), 'utf8');
		const kind = /kind:\s*['"](compile-error|compile-warning|compile)['"]/.exec(src)?.[1];
		if (!kind) continue;
		const t = (await import(pathToFileURL(path.join(dir, 'test.js')))).default;
		const files = fs.readdirSync(dir, { recursive: true }).map(String).filter((f) => f !== 'test.js');
		const comp = files.filter((f) => f.endsWith('.svelte') || /\.svelte\.(js|ts)$/.test(f));
		const group = kind;
		if (comp.length !== 1 || comp[0] !== 'main.svelte') {
			out(`${group}: not a single main.svelte`);
			continue;
		}
		const co = t.compileOptions ?? {};
		if (Object.keys(co).some((k) => !OPTIONS_OK.has(k)) || (co.experimental && Object.keys(co.experimental).some((k) => k !== 'async')) || typeof co.runes === 'function' || typeof co.customElement === 'function') {
			out(`${group}: compile options outside the subset`);
			continue;
		}
		const source = fs.readFileSync(path.join(dir, 'main.svelte'), 'utf8');
		let input;
		let metaPlaceholders = false;
		try {
			parse(source, { modern: true });
		} catch (e) {
			if (!META_CODES.has(e.code)) {
				out(`${group}: rejected by the reference parser`);
				continue;
			}
			try {
				parse(metaPlaceholderSource(source), { modern: true });
				metaPlaceholders = true;
			} catch {
				out(`${group}: rejected by the reference parser`);
				continue;
			}
		}
		try {
			input = convert(source, co, { metaPlaceholders });
		} catch (e) {
			if (e instanceof Unsupported) out(`${group}: construct not supported by the converter`);
			else {
				out(`${group}: converter failure`);
				if (flag('--verbose')) console.error(rel, e);
			}
			continue;
		}
		if (metaPlaceholders) viaPlaceholders++;
		rows.push({ rel, kind, expectedError: t.error?.code, expectedWarnings: t.warnings, input });
	}

	const model = modelCommand();
	const tmp = path.join(LEAN, '.lake', 'lean-check-input.json');
	fs.mkdirSync(path.dirname(tmp), { recursive: true });
	fs.writeFileSync(tmp, JSON.stringify(rows.map((r) => r.input)));
	const t0 = Date.now();
	const res = spawnSync(model.cmd, model.args, { cwd: LEAN, input: fs.readFileSync(tmp), maxBuffer: 1 << 30, encoding: 'utf8' });
	fs.rmSync(tmp, { force: true });
	if (res.status !== 0) {
		console.error(res.error ?? '', res.stdout?.slice(0, 2000), res.stderr?.slice(0, 2000));
		process.exit(2);
	}
	const outputs = JSON.parse(res.stdout);
	const seconds = ((Date.now() - t0) / 1000).toFixed(1);

	const stats = {};
	const inc = (k) => (stats[k] = (stats[k] ?? 0) + 1);
	// what a model that reports no diagnostic would score
	let baseline = 0;
	// agreeing compile-error tests for which `check` reports more decided errors than the expected one
	const additional = [];
	// the decided codes that some test of the subset expects
	const expected = new Set();
	const disagreements = [];
	const perCode = {};
	const pc = (code, k) => ((perCode[code] ??= { agree: 0, disagree: 0 })[k]++);
	rows.forEach((r, i) => {
		const o = outputs[i];
		if (o.error) {
			inc(`${r.kind}: model input error`);
			disagreements.push({ test: r.rel, why: 'model input error', detail: o.error });
			return;
		}
		const errs = o.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code);
		const warns = o.diagnostics.filter((d) => d.severity === 'warning').map((d) => d.code);
		if (r.kind === 'compile-error') {
			const e = r.expectedError;
			if (!C.has(e)) baseline++;
			else expected.add(e);
			if (C.has(e)) {
				if (errs.includes(e)) {
					inc('compile-error, decided code: reported (agree)');
					pc(e, 'agree');
					const extra = errs.filter((c, i) => c !== e || errs.indexOf(e) !== i);
					if (extra.length) additional.push({ test: r.rel, expected: e, additional: extra });
				} else {
					inc('compile-error, decided code: not reported');
					pc(e, 'disagree');
					disagreements.push({ test: r.rel, why: 'expected error not reported', expected: e, model: errs, mode: o.mode });
				}
			} else if (errs.length) {
				inc('compile-error, undecided code: model reports a decided error');
				disagreements.push({ test: r.rel, why: 'other decided error', expected: e, model: errs });
			} else inc('compile-error, undecided code: model reports no error (consistent)');
		} else {
			const expW = (r.expectedWarnings ?? []).filter((w) => C.has(w));
			if (expW.length === 0) baseline++;
			for (const w of expW) expected.add(w);
			if (errs.length) {
				inc(`${r.kind}: model rejects (disagree)`);
				for (const c of errs) pc(c, 'disagree');
				disagreements.push({ test: r.rel, why: 'model rejects an accepted component', model: errs, mode: o.mode });
				return;
			}
			if (r.kind === 'compile' && r.expectedWarnings === undefined) {
				inc('compile (no warning list): model accepts (agree)');
				return;
			}
			const a = [...expW].sort().join(',');
			const b = [...warns].sort().join(',');
			const sa = [...new Set(expW)].sort().join(',');
			const sb = [...new Set(warns)].sort().join(',');
			if (a === b) {
				inc(`${r.kind}: decided warnings agree`);
				for (const c of new Set(expW)) pc(c, 'agree');
			} else if (sa === sb) {
				inc(`${r.kind}: decided warnings agree as sets, not counts`);
				for (const c of new Set(expW)) pc(c, 'agree');
				disagreements.push({ test: r.rel, why: 'warning counts differ', expected: expW, model: warns });
			} else {
				inc(`${r.kind}: decided warnings differ`);
				for (const c of new Set([...expW, ...warns])) pc(c, expW.filter((x) => x === c).length === warns.filter((x) => x === c).length ? 'agree' : 'disagree');
				disagreements.push({ test: r.rel, why: 'warnings differ', expected: expW, model: warns, mode: o.mode });
			}
		}
	});

	console.log(`lean-check-diff: front end svelte/compiler parse -> tools/lean-check/convert.js; model ${model.how} (${seconds}s)`);
	console.log(`decided codes: ${C.size}`);
	console.log(`tests in the subset: ${rows.length} (of which ${viaPlaceholders} converted through placeholder elements)`);
	console.log('outside the subset:');
	for (const [k, v] of Object.entries(outside).sort()) console.log(`  ${k}: ${v}`);
	console.log('results:');
	for (const [k, v] of Object.entries(stats).sort()) console.log(`  ${k}: ${v}`);
	const agree = Object.entries(stats).filter(([k]) => /agree|consistent/.test(k) && !/disagree/.test(k)).reduce((a, [, v]) => a + v, 0);
	console.log(`agreement: ${agree} of ${rows.length}; a model that reports nothing: ${baseline} of ${rows.length}`);
	console.log(`agreeing compile-error tests with additional decided errors: ${additional.length}`);
	const untested = [...C].filter((c) => !expected.has(c)).sort();
	console.log(`decided codes that no test in the subset expects: ${untested.length}${untested.length ? ' (' + untested.join(', ') + ')' : ''}`);
	if (flag('--verbose')) {
		console.log('per code (tests that expect or get the code):');
		for (const [k, v] of Object.entries(perCode).sort()) console.log(`  ${k}: ${v.agree} agree, ${v.disagree} disagree`);
		console.log('disagreements:');
		for (const d of disagreements) console.log('  ' + JSON.stringify(d));
		console.log('additional errors (agreeing tests):');
		for (const d of additional) console.log('  ' + JSON.stringify(d));
	}
	const json = opt('--json');
	if (json) fs.writeFileSync(json, JSON.stringify({ stats, outside, perCode, disagreements, additional, baseline }, null, 1));
}

main();
