#!/usr/bin/env node
/**
 * Mutation testing of the conformance suite against the reference implementation.
 *
 *   node tools/mutation/run.js [--files <glob>]... [--sample N] [--seed S] [--jobs J]
 *                              [--timeout ms] [--timeout-factor F] [--work dir] [--out file]
 *                              [--refresh] [--recheck] [--list] [--no-report]
 *
 * Each mutant is the reference package (`svelte` as installed in node_modules) with one
 * AST-level change from the operator set of mutate.js, in one module under src/. The suite runs
 * against it through tests/adapters/mutant.js in a scratch copy of tests/ (slot.js), and the
 * mutant is
 *
 *   killed       a test that passes against the reference fails, or crashes its worker (the
 *                failure is confirmed by running that test alone, against the mutant, where it
 *                must fail again, and against the reference, where it must pass);
 *   timeout      a test that passes against the reference does not finish within its time limit
 *                (confirmed the same way);
 *   survived     every test that executes the mutated code passes;
 *   no-coverage  no test executes the mutated code.
 *
 * Only tests that execute the mutated code run against a mutant: a coverage run against an
 * instrumented copy of the package records which statements each test executes. Mutants of code
 * that runs when a module is evaluated, or once per process, run against the tests that execute
 * code of that module or of a module that imports it. Equivalent mutants are
 * identified by triage (tools/mutation/triage.json) and reported by report.js.
 *
 * --files     glob relative to the package root, e.g. 'src/internal/client/**'; repeatable, each
 *             glob is a stratum of the sample (default: the areas listed in DEFAULT_AREAS)
 * --sample    number of mutants, spread over the strata in proportion to the square root of their
 *             sizes (default: all)
 * --seed      seed of the sample (default 1)
 * --jobs      mutants run in parallel (default: half the CPUs)
 * --timeout   minimum time limit of a test in ms (default 10000); the limit is the larger of this
 *             and --timeout-factor (default 10) times the duration of the test in the baseline,
 *             but no more than the limit tests/harness/run.js uses
 * --work      scratch directory (default: <tmpdir>/svelte-spec-mutation)
 * --out       results, one JSON line per mutant, appended (default: <work>/results.jsonl); mutants
 *             already in it are not run again
 * --recheck   run again the undetected mutants of --out whose covering tests are not the ones they
 *             ran against: another set of tests executes the mutated code now, or one of those
 *             tests, or the harness, changed (each result records a fingerprint of its covering
 *             tests; results without one are run again)
 * --refresh   take a new snapshot of tests/ and recompute baseline and coverage
 * --list      print the sampled mutants and exit
 */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import crypto from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { parseArgs } from 'node:util';
import { analyze, apply, instrument, parse } from './mutate.js';
import { ensureSlot, ensureSnapshot, listPackageModules, REFERENCE_PKG, REPO_ROOT } from './slot.js';
import { groups, runAll, runWorker } from './runner.js';
import { writeReport } from './report.js';

const DEFAULT_AREAS = [
	'src/internal/client/**',
	'src/internal/server/**',
	'src/compiler/phases/**',
	'src/reactivity/**',
	'src/store/**',
	'src/motion/**',
	'src/attachments/**',
	'src/legacy/**'
];

const { values: args } = parseArgs({
	options: {
		files: { type: 'string', multiple: true },
		sample: { type: 'string' },
		seed: { type: 'string', default: '1' },
		jobs: { type: 'string' },
		timeout: { type: 'string', default: '10000' },
		'timeout-factor': { type: 'string', default: '10' },
		work: { type: 'string', default: path.join(os.tmpdir(), 'svelte-spec-mutation') },
		out: { type: 'string' },
		refresh: { type: 'boolean', default: false },
		list: { type: 'boolean', default: false },
		'no-report': { type: 'boolean', default: false },
		recheck: { type: 'boolean', default: false },
		help: { type: 'boolean', short: 'h', default: false }
	}
});

if (args.help) {
	const text = fs.readFileSync(new URL(import.meta.url), 'utf-8');
	console.log(/\/\*\*([\s\S]*?)\*\//.exec(text)?.[1].replace(/^ \* ?/gm, ''));
	process.exit(0);
}

const work = path.resolve(args.work);
const out_file = path.resolve(args.out ?? path.join(work, 'results.jsonl'));
const areas = args.files?.length ? args.files : DEFAULT_AREAS;
const jobs = Number(args.jobs ?? Math.max(1, Math.floor(os.availableParallelism() / 2)));
const timeout_floor = Number(args.timeout);
const timeout_factor = Number(args['timeout-factor']);
fs.mkdirSync(work, { recursive: true });

const log = (/** @type {string} */ s) => process.stderr.write(`[mutation] ${s}\n`);

// ---- mutants ---------------------------------------------------------------------------------

/** @param {string} glob */
function glob_re(glob) {
	let re = '';
	for (let i = 0; i < glob.length; i++) {
		const c = glob[i];
		if (c === '*' && glob[i + 1] === '*') {
			re += '.*';
			i++;
			if (glob[i + 1] === '/') i++;
		} else if (c === '*') re += '[^/]*';
		else if (c === '?') re += '[^/]';
		else re += c.replace(/[.+^${}()|[\]\\]/g, '\\$&');
	}
	return new RegExp(`^${re}$`);
}

const modules = listPackageModules();
/** @type {Map<string, string>} */
const sources = new Map(modules.map((f) => [f, fs.readFileSync(path.join(REFERENCE_PKG, f), 'utf-8')]));
/** @type {Map<string, ReturnType<typeof analyze>>} */
const analyses = new Map();
/** @type {Map<string, number>} */
const probe_offset = new Map();
let total_probes = 0;
for (const f of modules) {
	const a = analyze(f, /** @type {string} */ (sources.get(f)));
	analyses.set(f, a);
	probe_offset.set(f, total_probes);
	total_probes += a.probes.length;
}

/**
 * @typedef {import('./mutate.js').Mutant & { id: string, area: string, globalProbe: number, compiler: boolean }} Mutant
 */

const graph = import_graph();
/** test id -> modules it executes code of (computed from the coverage when first needed) */
/** @type {Map<string, Set<string>> | null} */
let files_by_test = null;
const compiler_files = compiler_graph();

/** @type {Mutant[]} */
const all_mutants = [];
for (const f of modules) {
	const area = areas.find((a) => glob_re(a).test(f));
	if (!area) continue;
	const seen = new Map();
	for (const m of /** @type {ReturnType<typeof analyze>} */ (analyses.get(f)).mutants) {
		let id = `${f}:${m.line}:${m.column}:${m.operator}`;
		const n = seen.get(id) ?? 0;
		seen.set(id, n + 1);
		if (n) id += `#${n}`;
		all_mutants.push({
			...m,
			id,
			area,
			globalProbe: m.probe === -1 ? -1 : /** @type {number} */ (probe_offset.get(f)) + m.probe,
			compiler: compiler_files.has(f)
		});
	}
}

const sample = choose_sample();
log(`${all_mutants.length} mutants in ${areas.length} areas; ${sample.length} sampled (seed ${args.seed})`);

if (args.list) {
	for (const m of sample) console.log(`${m.id}\t${JSON.stringify(m.original.slice(0, 80))} -> ${JSON.stringify(m.replacement.slice(0, 80))}`);
	process.exit(0);
}

// ---- snapshot, plan, baseline, coverage ----------------------------------------------------

ensureSnapshot(work, args.refresh);
if (args.refresh) {
	for (const f of ['plan.json', 'baseline.json', 'coverage.json']) fs.rmSync(path.join(work, f), { force: true });
	fs.rmSync(path.join(work, 'slots'), { recursive: true, force: true });
}

const base_slot = ensureSlot(work, 'base');

/** @type {import('./runner.js').PlannedTest[]} */
const plan = read_json(path.join(work, 'plan.json')) ?? (() => {
	log('planning');
	execFileSync(process.execPath, [path.join(import.meta.dirname, 'plan.js'), base_slot.dir, path.join(work, 'plan.json')], { stdio: 'inherit' });
	return read_json(path.join(work, 'plan.json'));
})();

/** @type {Record<string, { pass: string[], duration: number }>} */
const baseline = read_json(path.join(work, 'baseline.json')) ?? (await compute_baseline());

const reliable = plan.filter((t) => baseline[t.id] && baseline[t.id].pass.length > 0);
const by_id = new Map(reliable.map((t) => [t.id, t]));
log(`${plan.length} tests, ${reliable.length} pass reliably against the reference`);

const coverage = await load_coverage();

// ---- mutation run ----------------------------------------------------------------------------

/** digests of the files of each test directory of the snapshot, and of the harness and adapters */
/** @type {Map<string, string>} */
const test_digests = new Map();

/** tests found to fail against the reference when run alone or out of order */
const unreliable = new Set(read_json(path.join(work, 'unreliable.json')) ?? []);

/** @type {Set<string>} */
const done = new Set();
let rerun_count = 0;
if (fs.existsSync(out_file)) {
	const by_mutant = new Map(sample.map((m) => [m.id, m]));
	/** @type {string[]} */
	const keep = [];
	let dropped = 0;
	for (const line of fs.readFileSync(out_file, 'utf-8').split('\n')) {
		if (!line.trim()) continue;
		const r = JSON.parse(line);
		const m = by_mutant.get(r.id);
		// --recheck: undetected mutants whose covering tests changed (another set of tests, a test
		// whose files changed, or another harness) run again
		if (args.recheck && m && (r.status === 'survived' || r.status === 'no-coverage') && r.coveringHash !== covering_hash(select_tests(m).tests)) {
			dropped++;
			continue;
		}
		keep.push(line);
		done.add(r.id);
	}
	rerun_count = dropped;
	if (dropped) {
		fs.writeFileSync(out_file, keep.map((l) => l + '\n').join(''));
		log(`${dropped} undetected mutants have other covering tests now and run again`);
	}
}
const todo = sample.filter((m) => !done.has(m.id));
log(`${todo.length} mutants to run (${done.size} already in ${path.relative(process.cwd(), out_file)}), ${jobs} in parallel`);

/** mutated files currently written into slots, restored if the run is interrupted */
/** @type {Map<string, string>} */
const active = new Map();
for (const signal of /** @type {const} */ (['SIGINT', 'SIGTERM'])) {
	process.on(signal, () => {
		for (const [file, source] of active) fs.writeFileSync(file, source);
		process.exit(130);
	});
}

let next = 0;
let finished = 0;
const t0 = Date.now();
await Promise.all(
	Array.from({ length: Math.min(jobs, todo.length) }, async (_, i) => {
		const slot = ensureSlot(work, `m${i}`);
		// undo a mutation left behind by an interrupted run
		for (const f of modules) {
			const file = path.join(slot.pkg, f);
			if (fs.readFileSync(file, 'utf-8') !== sources.get(f)) fs.writeFileSync(file, /** @type {string} */ (sources.get(f)));
		}
		while (next < todo.length) {
			const m = todo[next++];
			const result = await run_mutant(slot, m);
			fs.appendFileSync(out_file, JSON.stringify(result) + '\n');
			finished++;
			if (finished % 10 === 0 || finished === todo.length) {
				const rate = (Date.now() - t0) / finished;
				log(`${finished}/${todo.length} (${Math.round(((todo.length - finished) * rate) / 60000)} min left)`);
			}
		}
	})
);
fs.writeFileSync(path.join(work, 'unreliable.json'), JSON.stringify([...unreliable], null, 1));

const meta_file = out_file.replace(/\.jsonl$/, '') + '.meta.json';
/** runs that wrote to out_file, oldest first (a --recheck after the suite grew adds one) */
/** @type {any[]} */
const history = read_json(meta_file)?.history ?? [];
history.push({
	date: new Date().toISOString(),
	snapshot: read_json(path.join(work, 'snapshot', 'snapshot.json'))?.created ?? null,
	tests: { total: plan.length, reliable: reliable.length },
	ran: todo.length,
	recheck: args.recheck,
	rerun: rerun_count
});
const meta = {
	reference: `svelte@${/VERSION = '([^']+)'/.exec(sources.get('src/version.js') ?? '')?.[1] ?? '?'}`,
	seed: Number(args.seed),
	sample: sample.length,
	areas,
	population: population_by_area(),
	tests: { total: plan.length, reliable: reliable.length, unreliable: [...unreliable] },
	timeout: { floor: timeout_floor, factor: timeout_factor },
	history
};
fs.writeFileSync(meta_file, JSON.stringify(meta, null, 1));
if (!args['no-report']) {
	writeReport({ results: out_file, meta, ids: new Set(sample.map((m) => m.id)) });
	log(`report written to ${path.relative(process.cwd(), path.join(REPO_ROOT, 'tools/mutation/report.json'))}`);
}

// ---- helpers ---------------------------------------------------------------------------------

/** @param {string} file */
function read_json(file) {
	try {
		return JSON.parse(fs.readFileSync(file, 'utf-8'));
	} catch {
		return undefined;
	}
}

/** Runs the whole suite twice against the reference; a test mode counts if it passed both times. */
async function compute_baseline() {
	/** @type {Record<string, { pass: string[], duration: number }>} */
	const result = {};
	/** @type {Array<Map<string, import('./runner.js').TestOutcome>>} */
	const runs = [];
	for (let run = 0; run < 2; run++) {
		log(`baseline run ${run + 1}/2`);
		const outcomes = await runAll({ slot: base_slot, tests: plan, parallel: jobs, watchdog: (t) => t.timeout });
		runs.push(new Map(outcomes.map((o) => [o.id, o])));
	}
	for (const t of plan) {
		const [a, b] = runs.map((r) => r.get(t.id));
		if (!a || !b || a.harness || b.harness) continue;
		const pass = Object.keys(a.modes).filter((m) => a.modes[m] === 'pass' && b.modes[m] === 'pass');
		const flaky = Object.keys(a.modes).some((m) => a.modes[m] !== b.modes[m]);
		if (flaky) continue;
		result[t.id] = { pass, duration: Math.max(a.duration, b.duration) };
	}
	fs.writeFileSync(path.join(work, 'baseline.json'), JSON.stringify(result));
	return result;
}

/**
 * Runs the suite once against an instrumented copy of the package and returns, per test, the bit
 * set of the probes it executed, plus the probes executed when modules are evaluated.
 * @returns {Promise<{ tests: Map<string, Buffer>, static: Buffer }>}
 */
async function load_coverage() {
	const file = path.join(work, 'coverage.json');
	let data = read_json(file);
	if (!data || data.probes !== total_probes) {
		log(`coverage run (${total_probes} probes)`);
		const slot = ensureSlot(work, 'coverage');
		for (const f of modules) {
			const a = /** @type {ReturnType<typeof analyze>} */ (analyses.get(f));
			fs.writeFileSync(path.join(slot.pkg, f), instrument(/** @type {string} */ (sources.get(f)), a.probes, /** @type {number} */ (probe_offset.get(f)), total_probes));
		}
		const cov_dir = path.join(work, 'coverage-raw');
		fs.rmSync(cov_dir, { recursive: true, force: true });
		fs.mkdirSync(cov_dir, { recursive: true });
		const modules_file = path.join(work, 'coverage-modules.json');
		fs.writeFileSync(modules_file, JSON.stringify(modules.map((f) => path.join(slot.pkg, f))));
		await runAll({
			slot,
			tests: reliable,
			parallel: jobs,
			watchdog: (t) => t.timeout,
			env: {
				SVELTE_MUTATION_COVERAGE: path.join(import.meta.dirname, 'coverage-hook.js'),
				SVELTE_MUTATION_COVERAGE_OUT: path.join(cov_dir, 'cov'),
				SVELTE_MUTATION_PROBES: String(total_probes),
				SVELTE_MUTATION_MODULES: modules_file
			}
		});
		data = summarize_coverage(cov_dir);
		fs.writeFileSync(file, JSON.stringify(data));
	} else if (!data.once) {
		data = summarize_coverage(path.join(work, 'coverage-raw'));
		fs.writeFileSync(file, JSON.stringify(data));
	}
	return {
		static: Buffer.from(data.static, 'base64'),
		once: Buffer.from(data.once, 'base64'),
		tests: new Map(Object.entries(data.tests).map(([id, b]) => [id, Buffer.from(/** @type {string} */ (b), 'base64')]))
	};
}

/**
 * Reads the files written by coverage-hook.js (one per worker process, tests in the order they
 * ran). Besides the probes of each test and those executed at module evaluation (`static`), it
 * computes `once`: probes of code that runs once per process, such as lazy initialization guarded
 * by a module-level flag. Only the first test of a worker that needs such code executes it, so
 * per-test coverage does not tell which tests depend on it. A probe is taken to be one if it is
 * executed in at least two workers and, in each of them, by exactly one test, which is the first
 * test of that worker to enter the enclosing function or to execute code of the module, while more
 * tests of some worker execute code of that module.
 * @param {string} cov_dir
 */
function summarize_coverage(cov_dir) {
	const size = Math.ceil(total_probes / 8);
	/** @type {Int32Array} */
	const fn_of = new Int32Array(total_probes).fill(-1);
	/** @type {Int32Array} */
	const module_of = new Int32Array(total_probes);
	modules.forEach((f, mi) => {
		const a = /** @type {ReturnType<typeof analyze>} */ (analyses.get(f));
		const o = /** @type {number} */ (probe_offset.get(f));
		a.probes.forEach((p, i) => {
			fn_of[o + i] = p.kind === 'before' ? (p.fn === -1 ? -1 : o + p.fn) : -1;
			module_of[o + i] = mi;
		});
	});

	/** @type {Record<string, Buffer>} */
	const tests = {};
	const st = Buffer.alloc(size);
	// per probe: workers in which it qualifies / is hit; whether its function is entered by several tests
	const hit_workers = new Uint16Array(total_probes);
	const ok_workers = new Uint16Array(total_probes);
	const shared = new Uint8Array(total_probes);

	for (const name of fs.readdirSync(cov_dir)) {
		const first = new Int32Array(total_probes).fill(-1);
		const count = new Uint32Array(total_probes);
		const module_first = new Int32Array(modules.length).fill(-1);
		const module_count = new Uint32Array(modules.length);
		let index = 0;
		for (const line of fs.readFileSync(path.join(cov_dir, name), 'utf-8').split('\n')) {
			if (!line) continue;
			const entry = JSON.parse(line);
			const bits = Buffer.from(entry.hits, 'base64');
			if (entry.static) {
				for (let i = 0; i < size; i++) st[i] |= bits[i];
				continue;
			}
			const t = index++;
			/** @type {Set<number>} */
			const touched = new Set();
			for (let byte = 0; byte < size; byte++) {
				if (!bits[byte]) continue;
				for (let b = 0; b < 8; b++) {
					if (!(bits[byte] & (1 << b))) continue;
					const p = byte * 8 + b;
					count[p]++;
					if (first[p] === -1) first[p] = t;
					touched.add(module_of[p]);
				}
			}
			for (const mi of touched) {
				module_count[mi]++;
				if (module_first[mi] === -1) module_first[mi] = t;
			}
			const prev = tests[entry.id];
			if (prev) for (let i = 0; i < size; i++) bits[i] |= prev[i];
			tests[entry.id] = bits;
		}
		for (let p = 0; p < total_probes; p++) {
			if (count[p] === 0) continue;
			hit_workers[p]++;
			const fn = fn_of[p];
			const m = module_of[p];
			if (count[p] === 1 && (first[p] === module_first[m] || (fn !== -1 && first[p] === first[fn]))) ok_workers[p]++;
			if (module_count[m] > 1 || (fn !== -1 && count[fn] > 1)) shared[p] = 1;
		}
	}
	const once = Buffer.alloc(size);
	for (let p = 0; p < total_probes; p++) {
		if (hit_workers[p] >= 2 && ok_workers[p] === hit_workers[p] && shared[p]) once[p >> 3] |= 1 << (p & 7);
	}
	return {
		probes: total_probes,
		static: st.toString('base64'),
		once: once.toString('base64'),
		tests: Object.fromEntries(Object.entries(tests).map(([id, b]) => [id, b.toString('base64')]))
	};
}

/** @param {Buffer} bits @param {number} i */
function has(bits, i) {
	return (bits[i >> 3] & (1 << (i & 7))) !== 0;
}

/**
 * Tests that execute a non-static probe of `file` or of a module that imports it.
 * @param {string} file
 */
function tests_of_module(file) {
	if (!files_by_test) {
		/** @type {string[]} */
		const file_of_probe = new Array(total_probes);
		for (const f of modules) {
			const a = /** @type {ReturnType<typeof analyze>} */ (analyses.get(f));
			const o = /** @type {number} */ (probe_offset.get(f));
			for (let i = 0; i < a.probes.length; i++) file_of_probe[o + i] = f;
		}
		files_by_test = new Map();
		for (const [id, bits] of coverage.tests) {
			/** @type {Set<string>} */
			const files = new Set();
			for (let byte = 0; byte < bits.length; byte++) {
				if (!bits[byte]) continue;
				for (let b = 0; b < 8; b++) if (bits[byte] & (1 << b)) files.add(file_of_probe[byte * 8 + b]);
			}
			files_by_test.set(id, files);
		}
	}
	const related = new Set([file]);
	for (const [f, deps] of graph) if (deps.includes(file)) related.add(f);
	return new Set(
		[.../** @type {Map<string, Set<string>>} */ (files_by_test)]
			.filter(([, files]) => [...related].some((f) => files.has(f)))
			.map(([id]) => id)
	);
}

/**
 * Tests to run against a mutant, the fastest first. Mutants of code that runs when its module is
 * evaluated, or once per process (where per-test coverage says nothing), run against the tests
 * that execute any code of that module or of a module importing it.
 * @param {Mutant} m
 */
function select_tests(m) {
	const is_static =
		m.static || m.globalProbe === -1 || has(coverage.static, m.globalProbe) || has(coverage.once, m.globalProbe);
	const module_tests = is_static ? tests_of_module(m.file) : null;
	const tests = reliable.filter((t) => {
		if (unreliable.has(t.id)) return false;
		if (module_tests?.has(t.id)) return true;
		const bits = coverage.tests.get(t.id);
		return !!bits && m.globalProbe !== -1 && has(bits, m.globalProbe);
	});
	tests.sort((a, b) => baseline[a.id].duration - baseline[b.id].duration);
	return { tests, everything: is_static };
}

/** @param {string} dir */
function digest_dir(dir) {
	const hash = crypto.createHash('sha1');
	/** @param {string} rel */
	const walk = (rel) => {
		for (const e of fs.readdirSync(path.join(dir, rel), { withFileTypes: true }).sort((a, b) => (a.name < b.name ? -1 : 1))) {
			const r = rel ? `${rel}/${e.name}` : e.name;
			if (e.isDirectory()) walk(r);
			else if (e.isFile()) hash.update(r).update('\0').update(fs.readFileSync(path.join(dir, r))).update('\0');
		}
	};
	walk('');
	return hash.digest('hex');
}

/**
 * Fingerprint of the tests a mutant runs against: their ids and the contents of their directories
 * in the snapshot, plus the harness and the adapters (tests/harness, tests/adapters).
 * @param {import('./runner.js').PlannedTest[]} tests
 */
function covering_hash(tests) {
	const snap = path.join(work, 'snapshot', 'tests');
	const digest = (/** @type {string} */ key, /** @type {string} */ dir) => {
		let d = test_digests.get(key);
		if (d === undefined) test_digests.set(key, (d = fs.existsSync(dir) ? digest_dir(dir) : 'missing'));
		return d;
	};
	const hash = crypto.createHash('sha1');
	hash.update(digest(' harness', path.join(snap, 'harness'))).update(digest(' adapters', path.join(snap, 'adapters')));
	for (const id of tests.map((t) => t.id).sort()) hash.update(`\n${id}\0${digest(id, path.join(snap, 'suite', id))}`);
	return hash.digest('hex').slice(0, 16);
}

/** @param {import('./runner.js').PlannedTest} t @param {boolean} compiler */
function watchdog(t, compiler) {
	const limit = Math.max(timeout_floor, timeout_factor * (baseline[t.id]?.duration ?? 1000)) + (compiler ? 5000 : 0);
	return Math.min(t.timeout, limit);
}

/**
 * @param {import('./runner.js').TestOutcome} r
 * @returns {boolean} whether the outcome differs from the baseline
 */
function failed(r) {
	if (r.harness) return true;
	return baseline[r.id].pass.some((mode) => r.modes[mode] !== 'pass');
}

/**
 * @param {ReturnType<typeof ensureSlot>} slot
 * @param {Mutant} m
 */
async function run_mutant(slot, m) {
	const started = Date.now();
	const target = path.join(slot.pkg, m.file);
	const original = /** @type {string} */ (sources.get(m.file));
	const mutated = apply(original, m);
	const env = { SVELTE_MUTATION_COMPILER_KEY: m.compiler ? `m-${crypto.createHash('sha1').update(m.id).digest('hex').slice(0, 12)}` : '' };
	const base_env = { SVELTE_MUTATION_COMPILER_KEY: '' };
	const { tests, everything } = select_tests(m);

	const result = {
		id: m.id,
		file: m.file,
		line: m.line,
		column: m.column,
		area: m.area,
		operator: m.operator,
		original: m.original.length > 200 ? m.original.slice(0, 200) + '…' : m.original,
		replacement: m.replacement.length > 200 ? m.replacement.slice(0, 200) + '…' : m.replacement,
		compiler: m.compiler,
		static: everything,
		covering: tests.length,
		coveringHash: covering_hash(tests),
		status: /** @type {'killed' | 'timeout' | 'survived' | 'no-coverage'} */ ('survived'),
		/** @type {string | undefined} */ killer: undefined,
		/** @type {string | undefined} */ error: undefined,
		/** @type {string[] | undefined} */ orderDependent: undefined,
		run: 0,
		ms: 0
	};
	if (tests.length === 0) {
		result.status = 'no-coverage';
		return result;
	}

	/** @type {Set<string>} */
	const completed = new Set();
	active.set(target, original);
	try {
		for (let attempt = 0; attempt < 8; attempt++) {
			fs.writeFileSync(target, mutated);
			/** @type {import('./runner.js').TestOutcome | null} */
			let culprit = null;
			const remaining = tests.filter((t) => !completed.has(t.id) && !unreliable.has(t.id));
			// smaller worker groups first: they finish sooner
			for (const g of groups(remaining).sort((a, b) => a.length - b.length)) {
				const r = await runWorker({
					slot,
					tests: g,
					dev: g[0].dev,
					env,
					watchdog: (t) => watchdog(t, m.compiler),
					onResult: (o) => {
						result.run++;
						if (failed(o)) {
							culprit = o;
							return true;
						}
						completed.add(o.id);
					}
				});
				if (r.stopped || culprit) break;
			}
			if (!culprit) return result;

			// confirm: run alone, the test fails against the mutant and passes against the reference
			const c = /** @type {import('./runner.js').TestOutcome} */ (culprit);
			const t = /** @type {import('./runner.js').PlannedTest} */ (by_id.get(c.id));
			const alone = (await runWorker({ slot, tests: [t], dev: t.dev, env, watchdog: (x) => watchdog(x, m.compiler) })).outcomes[0];
			fs.writeFileSync(target, original);
			const check = (await runWorker({ slot, tests: [t], dev: t.dev, env: base_env, watchdog: (x) => x.timeout })).outcomes[0];
			if (!check || failed(check)) {
				unreliable.add(c.id);
				log(`test ${c.id} fails against the reference when run alone; excluded`);
			} else if (alone && failed(alone)) {
				result.status = c.harness === 'timeout' ? 'timeout' : 'killed';
				result.killer = c.id;
				result.error = (c.error ?? c.harness ?? '').split('\n').slice(0, 3).join('\n').slice(0, 400);
				return result;
			} else {
				// fails only after other tests in the same worker: not counted
				completed.add(c.id);
				result.orderDependent = [...(result.orderDependent ?? []), c.id];
			}
		}
		// eight tests failed against the mutant, none of them alone: the mutant leaks state between tests
		result.status = 'killed';
		result.killer = result.orderDependent?.[0];
		return result;
	} finally {
		fs.writeFileSync(target, original);
		active.delete(target);
		result.ms = Date.now() - started;
	}
}

/**
 * Static imports of every module of the package (relative specifiers and the package's own
 * `#...` import map), as a map from module to the modules it imports.
 */
function import_graph() {
	const imports = /** @type {Record<string, any>} */ (JSON.parse(fs.readFileSync(path.join(REFERENCE_PKG, 'package.json'), 'utf-8')).imports);
	/** @type {Map<string, string[]>} */
	const graph = new Map();
	for (const f of modules) {
		const source = /** @type {string} */ (sources.get(f));
		const ast = /** @type {any} */ (parse(source));
		/** @type {string[]} */
		const specs = [];
		for (const node of ast.body) {
			if ((node.type === 'ImportDeclaration' || node.type === 'ExportAllDeclaration' || node.type === 'ExportNamedDeclaration') && node.source) specs.push(node.source.value);
		}
		for (const s of source.matchAll(/import\(\s*['"]([^'"]+)['"]\s*\)/g)) specs.push(s[1]);
		/** @type {string[]} */
		const deps = [];
		for (const s of specs) {
			let target = null;
			if (s.startsWith('.')) target = path.posix.normalize(path.posix.join(path.posix.dirname(f), s));
			else if (imports[s]) {
				const v = imports[s];
				target = (typeof v === 'string' ? v : v.default).replace(/^\.\//, '');
			}
			if (target && sources.has(target)) deps.push(target);
		}
		graph.set(f, deps);
	}
	return graph;
}

/** Modules reachable from the compiler entry point (their mutants change compiled output). */
function compiler_graph() {
	/** @type {Set<string>} */
	const seen = new Set();
	const queue = ['src/compiler/index.js'];
	while (queue.length) {
		const f = /** @type {string} */ (queue.pop());
		if (seen.has(f)) continue;
		seen.add(f);
		queue.push(...(graph.get(f) ?? []));
	}
	return seen;
}

/** Number of mutants per area in the whole population (for weighting) */
function population_by_area() {
	/** @type {Record<string, number>} */
	const out = {};
	for (const m of all_mutants) out[m.area] = (out[m.area] ?? 0) + 1;
	return out;
}

/** Stratified, seeded sample of valid mutants. */
function choose_sample() {
	/** @type {Map<string, Mutant[]>} */
	const strata = new Map(areas.map((a) => [a, []]));
	for (const m of all_mutants) /** @type {Mutant[]} */ (strata.get(m.area)).push(m);
	const n = args.sample === undefined ? all_mutants.length : Number(args.sample);

	// quotas proportional to the square root of the stratum sizes, capped by the sizes
	/** @type {Map<string, number>} */
	const quota = new Map();
	let left = n;
	let open = areas.filter((a) => /** @type {Mutant[]} */ (strata.get(a)).length > 0);
	while (left > 0 && open.length) {
		const weight = open.reduce((s, a) => s + Math.sqrt(/** @type {Mutant[]} */ (strata.get(a)).length), 0);
		let given = 0;
		for (const a of open) {
			const size = /** @type {Mutant[]} */ (strata.get(a)).length;
			const want = Math.max(1, Math.round((left * Math.sqrt(size)) / weight));
			const q = Math.min(size - (quota.get(a) ?? 0), want);
			quota.set(a, (quota.get(a) ?? 0) + q);
			given += q;
		}
		left -= given;
		open = open.filter((a) => (quota.get(a) ?? 0) < /** @type {Mutant[]} */ (strata.get(a)).length);
		if (given === 0) break;
	}
	if (left < 0) {
		// rounding: take the excess from the largest quotas
		const order = [...quota.entries()].sort((a, b) => b[1] - a[1]);
		for (let i = 0; left < 0; i = (i + 1) % order.length) {
			order[i][1]--;
			quota.set(order[i][0], order[i][1]);
			left++;
		}
	}

	const rand = mulberry32(Number(args.seed));
	/** @type {Mutant[]} */
	const out = [];
	for (const a of areas) {
		const list = [.../** @type {Mutant[]} */ (strata.get(a))];
		for (let i = list.length - 1; i > 0; i--) {
			const j = Math.floor(rand() * (i + 1));
			[list[i], list[j]] = [list[j], list[i]];
		}
		let q = quota.get(a) ?? 0;
		for (const m of list) {
			if (q === 0) break;
			try {
				parse(apply(/** @type {string} */ (sources.get(m.file)), m));
			} catch {
				continue; // not a valid module
			}
			out.push(m);
			q--;
		}
	}
	return out;
}

/** @param {number} seed */
function mulberry32(seed) {
	let a = seed >>> 0;
	return () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
