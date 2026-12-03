#!/usr/bin/env node
/**
 * Conformance test runner.
 *
 *   node tests/harness/run.js [filters...] [--adapter path] [--level language|diagnostic|reference]
 *                             [--bail] [--json out.json] [--verbose] [--workers n]
 *
 * Filters are substrings matched against `tests/suite/<test>` paths. See tests/harness/README.md.
 */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fork } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { parseArgs } from 'node:util';
import { loadAdapter } from './adapter.js';
import { installHooks, withGraph } from './hooks.js';
import { LEVELS, validateTest } from './api.js';

const HARNESS_DIR = path.dirname(fileURLToPath(import.meta.url));
const TESTS_ROOT = path.resolve(HARNESS_DIR, '..');
const SUITE_ROOT = path.join(TESTS_ROOT, 'suite');
const REPO_ROOT = path.resolve(TESTS_ROOT, '..');
const WORKER = path.join(HARNESS_DIR, 'worker.js');

const { values: args, positionals: filters } = parseArgs({
	allowPositionals: true,
	options: {
		adapter: { type: 'string', default: path.join(TESTS_ROOT, 'adapters', 'reference.js') },
		level: { type: 'string', default: 'reference' },
		bail: { type: 'boolean', default: false },
		json: { type: 'string' },
		verbose: { type: 'boolean', short: 'v', default: false },
		workers: { type: 'string' },
		help: { type: 'boolean', short: 'h', default: false }
	}
});

if (args.help) {
	console.log(
		'usage: node tests/harness/run.js [filters...] [--adapter path] [--level language|diagnostic|reference] [--bail] [--json out.json] [--verbose] [--workers n]'
	);
	process.exit(0);
}

const level = /** @type {import('./api.js').ConformanceLevel} */ (args.level);
if (!LEVELS.includes(level)) {
	console.error(`--level must be one of ${LEVELS.join(', ')} (got ${JSON.stringify(args.level)})`);
	process.exit(2);
}

const color = process.stdout.isTTY && !process.env.NO_COLOR;
/** @param {string} c @param {string} s */
const paint = (c, s) => (color ? `\x1b[${c}m${s}\x1b[0m` : s);
const red = (/** @type {string} */ s) => paint('31', s);
const green = (/** @type {string} */ s) => paint('32', s);
const yellow = (/** @type {string} */ s) => paint('33', s);
const dim = (/** @type {string} */ s) => paint('2', s);

const adapter_path = path.resolve(args.adapter);
const { adapter, url: adapterUrl } = await loadAdapter(adapter_path);
installHooks({ adapterUrl, packageName: adapter.packageName, dev: false, testsRoot: TESTS_ROOT });

// ---- expected failures -------------------------------------------------------------------
const xfail_file = adapter_path.replace(/\.[cm]?js$/, '') + '.expected-failures.json';
/** @type {Map<string, string>} */
const xfails = new Map();
if (fs.existsSync(xfail_file)) {
	const entries = JSON.parse(fs.readFileSync(xfail_file, 'utf-8'));
	if (!Array.isArray(entries)) throw new Error(`${xfail_file} must contain an array`);
	for (const e of entries) {
		if (typeof e?.test !== 'string' || typeof e?.reason !== 'string') {
			throw new Error(`${xfail_file}: every entry needs "test" and "reason" strings`);
		}
		xfails.set(e.test, e.reason);
	}
}

// ---- discovery -----------------------------------------------------------------------------
/** @returns {string[]} test ids (paths relative to tests/suite) */
function discover() {
	/** @type {string[]} */
	const out = [];
	/** @param {string} rel */
	const walk = (rel) => {
		const abs = path.join(SUITE_ROOT, rel);
		let entries;
		try {
			entries = fs.readdirSync(abs, { withFileTypes: true });
		} catch {
			return;
		}
		if (rel && entries.some((e) => e.isFile() && e.name === 'test.js')) {
			out.push(rel);
			return;
		}
		for (const e of entries) {
			if (e.isDirectory() && !e.name.startsWith('.') && e.name !== 'node_modules') {
				walk(rel ? `${rel}/${e.name}` : e.name);
			}
		}
	};
	walk('');
	return out.sort();
}

/** @param {string} id */
function matches(id) {
	if (filters.length === 0) return true;
	const candidates = [id, `suite/${id}`, `tests/suite/${id}`, path.join(SUITE_ROOT, id)];
	return filters.some((f) => {
		const filter = f.replace(/^\.\//, '').replace(/\/$/, '');
		return candidates.some((c) => c.includes(filter));
	});
}

const ids = discover().filter(matches);

/**
 * @typedef {{ mode: string, status: 'pass' | 'fail' | 'skip', error?: string, duration: number }} ModeResult
 * @typedef {{ id: string, results: ModeResult[], output: string[] }} TestResult
 */

/** @type {Map<string, TestResult>} */
const results = new Map();
/** @type {Array<{ id: string, dir: string, dev: boolean, async: boolean, isolate: boolean, timeout: number }>} */
const runnable = [];

for (const id of ids) {
	const dir = path.join(SUITE_ROOT, id);
	try {
		const def = (await import(withGraph(pathToFileURL(path.join(dir, 'test.js')).href, 'server'))).default;
		const problems = validateTest(def);
		if (problems.length) throw new Error(`Invalid test definition:\n  - ${problems.join('\n  - ')}`);
		if (LEVELS.indexOf(def.level ?? 'language') > LEVELS.indexOf(level)) {
			// the test exercises only requirements of a stricter level than the one being run
			results.set(id, {
				id,
				results: [{ mode: def.kind, status: 'skip', error: `level ${def.level}`, duration: 0 }],
				output: []
			});
			if (args.verbose) console.log(`${dim('SKIP ')} ${id} ${dim(`(level ${def.level}, running at level ${level})`)}`);
			continue;
		}
		const modes = def.modes?.length ?? 3;
		runnable.push({
			id,
			dir,
			dev: !!def.compileOptions?.dev,
			async: !!def.compileOptions?.experimental?.async,
			isolate: !!def.isolate,
			timeout: (def.timeout ?? 5000) * modes + 15000
		});
	} catch (e) {
		results.set(id, {
			id,
			results: [{ mode: 'load', status: 'fail', error: String(/** @type {any} */ (e)?.stack ?? e), duration: 0 }],
			output: []
		});
	}
}

// ---- execution -----------------------------------------------------------------------------
const started = Date.now();
let bailed = false;
/** @type {Set<import('node:child_process').ChildProcess>} */
const live = new Set();

/** @param {TestResult} result */
function is_failure(result) {
	return result.results.some((r) => r.status === 'fail' && !xfail_reason(result.id, r.mode));
}

/**
 * @param {string} id
 * @param {string} mode
 */
function xfail_reason(id, mode) {
	return xfails.get(`${id} [${mode}]`) ?? xfails.get(id);
}

/** @param {TestResult} result */
function record(result) {
	results.set(result.id, result);
	if (args.verbose) {
		for (const r of result.results) {
			const label = `${result.id} [${r.mode}]`;
			const reason = xfail_reason(result.id, r.mode);
			if (r.status === 'pass') console.log(`${reason ? red('XPASS') : green('PASS ')} ${label} ${dim(`${r.duration}ms`)}`);
			else console.log(`${reason ? yellow('XFAIL') : red('FAIL ')} ${label}`);
		}
		for (const line of result.output) console.log(dim(`      ${line.replace(/\n/g, '\n      ')}`));
	} else if (process.stdout.isTTY) {
		process.stdout.write(is_failure(result) ? red('F') : '.');
	}
	if (args.bail && is_failure(result)) {
		bailed = true;
		for (const child of live) child.kill();
	}
}

/**
 * Runs a list of tests in a worker; respawns on crash or hang.
 * @param {typeof runnable} tests
 * @param {boolean} dev
 * @returns {Promise<void>}
 */
function run_worker(tests, dev) {
	return new Promise((resolve) => {
		if (tests.length === 0 || bailed) return resolve();

		const queue = [...tests];
		const child = fork(WORKER, [], {
			cwd: REPO_ROOT,
			stdio: ['ignore', 'inherit', 'inherit', 'ipc'],
			execArgv: ['--no-warnings=ExperimentalWarning', '--stack-trace-limit=50']
		});
		live.add(child);

		/** @type {string | null} */
		let current = null;
		/** @type {NodeJS.Timeout | undefined} */
		let watchdog;
		let finished = false;

		child.on('message', (/** @type {any} */ msg) => {
			if (msg.type === 'start') {
				current = msg.id;
				const t = queue.find((q) => q.id === msg.id);
				clearTimeout(watchdog);
				watchdog = setTimeout(() => {
					if (current) {
						record({
							id: current,
							results: [{ mode: 'harness', status: 'fail', error: `test did not finish within ${t?.timeout}ms (worker killed)`, duration: t?.timeout ?? 0 }],
							output: []
						});
					}
					child.kill('SIGKILL');
				}, t?.timeout ?? 60000);
			} else if (msg.type === 'result') {
				clearTimeout(watchdog);
				const i = queue.findIndex((q) => q.id === msg.id);
				if (i !== -1) queue.splice(i, 1);
				current = null;
				record({ id: msg.id, results: msg.results, output: msg.output });
			} else if (msg.type === 'done') {
				finished = true;
				clearTimeout(watchdog);
			}
		});

		child.on('exit', (code, signal) => {
			clearTimeout(watchdog);
			live.delete(child);
			if (bailed) return resolve();
			if (!finished) {
				if (current && !results.has(current)) {
					record({
						id: current,
						results: [{ mode: 'harness', status: 'fail', error: `worker crashed (code ${code}, signal ${signal})`, duration: 0 }],
						output: []
					});
				}
				const remaining = queue.filter((q) => q.id !== current && !results.has(q.id));
				run_worker(remaining, dev).then(resolve);
			} else {
				resolve();
			}
		});

		child.send({
			type: 'run',
			adapter: adapter_path,
			dev,
			verbose: args.verbose,
			level,
			tests: queue.map(({ id, dir }) => ({ id, dir }))
		});
	});
}

// `experimental.async` sets a process-wide flag in the runtime once such a component loads, so
// async tests get their own workers, as do dev tests.
const groups = [
	[false, false],
	[false, true],
	[true, false],
	[true, true]
].map(([dev, async]) => ({ dev, tests: runnable.filter((t) => !t.isolate && t.dev === dev && t.async === async) }));
const max_workers = args.workers ? Math.max(1, Number(args.workers)) : Math.max(1, os.availableParallelism() - 1);
const total_workers = Math.max(1, Math.min(max_workers, Math.ceil(runnable.length / 20)));

/** @type {Promise<void>[]} */
const jobs = [];
for (const { dev, tests: group } of groups) {
	if (group.length === 0) continue;
	const share = Math.max(1, Math.round((total_workers * group.length) / Math.max(1, runnable.length)));
	/** @type {Array<typeof runnable>} */
	const chunks = Array.from({ length: Math.min(share, group.length) }, () => []);
	group.forEach((t, i) => chunks[i % chunks.length].push(t));
	for (const chunk of chunks) jobs.push(run_worker(chunk, dev));
}
// Tests with `isolate: true` leave runtime state behind (for example batches of the reference that
// no public API can complete), so each runs in a worker of its own, at most `max_workers` at once.
const isolated = runnable.filter((t) => t.isolate);
jobs.push(
	...Array.from({ length: Math.min(max_workers, isolated.length) }, async () => {
		for (let t = isolated.shift(); t; t = isolated.shift()) await run_worker([t], t.dev);
	})
);
await Promise.all(jobs);
if (!args.verbose && process.stdout.isTTY && results.size > 0) process.stdout.write('\n');

// ---- report --------------------------------------------------------------------------------
let pass = 0;
let fail = 0;
let xfail = 0;
let xpass = 0;
let skip = 0;
// Expected failures are recorded against the reference level. At a weaker level an assertion an
// entry is about may be relaxed, so a listed test that passes is reported but is not an error.
let xpass_relaxed = 0;
/** @type {string[]} */
const failures = [];
/** @type {any[]} */
const json_results = [];

for (const id of ids) {
	const result = results.get(id);
	if (!result) continue;
	for (const r of result.results) {
		const reason = xfail_reason(id, r.mode);
		let status;
		if (r.status === 'skip') {
			skip++;
			status = 'skip';
		} else if (r.status === 'pass') {
			if (reason && level !== 'reference') {
				xpass_relaxed++;
				status = 'xpass-relaxed';
			} else if (reason) {
				xpass++;
				status = 'xpass';
				failures.push(`${red('STALE XFAIL')} ${id} [${r.mode}]\n    passes but is listed in ${path.relative(REPO_ROOT, xfail_file)} (${reason}); remove the entry`);
			} else {
				pass++;
				status = 'pass';
			}
		} else if (reason) {
			xfail++;
			status = 'xfail';
		} else {
			fail++;
			status = 'fail';
			let text = `${red('FAIL')} ${id} [${r.mode}]\n    ${(r.error ?? '').replace(/\n/g, '\n    ')}`;
			if (result.output.length && !args.verbose) {
				text += `\n    ${dim('captured output:')}\n      ${dim(result.output.join('\n').replace(/\n/g, '\n      '))}`;
			}
			failures.push(text);
		}
		json_results.push({
			test: id,
			mode: r.mode,
			status,
			duration: r.duration,
			error: status === 'skip' ? undefined : r.error,
			xfailReason: reason
		});
	}
}

// expected-failure entries that refer to nothing
/** @type {string[]} */
const unknown_xfails = [];
if (filters.length === 0) {
	for (const key of xfails.keys()) {
		const id = key.replace(/ \[[a-z-]+\]$/, '');
		if (!fs.existsSync(path.join(SUITE_ROOT, id, 'test.js'))) unknown_xfails.push(key);
	}
}
for (const key of unknown_xfails) {
	failures.push(`${red('STALE XFAIL')} ${key}\n    no such test (listed in ${path.relative(REPO_ROOT, xfail_file)})`);
}

if (failures.length) console.log('\n' + failures.join('\n\n') + '\n');

const not_run = ids.filter((id) => !results.has(id)).length;
const summary = [
	green(`${pass} passed`),
	fail ? red(`${fail} failed`) : `${fail} failed`,
	xfail ? yellow(`${xfail} expected failures`) : null,
	xpass ? red(`${xpass} stale expected failures`) : null,
	xpass_relaxed ? `${xpass_relaxed} expected failures passing at level ${level}` : null,
	skip ? dim(`${skip} skipped (stricter level)`) : null,
	not_run ? yellow(`${not_run} not run`) : null
]
	.filter(Boolean)
	.join(', ');
console.log(
	`${adapter.name}${adapter.version ? ` ${adapter.version}` : ''} [level ${level}]: ${ids.length} tests, ${summary} ${dim(`(${((Date.now() - started) / 1000).toFixed(2)}s)`)}`
);

if (args.json) {
	fs.mkdirSync(path.dirname(path.resolve(args.json)), { recursive: true });
	fs.writeFileSync(
		args.json,
		JSON.stringify(
			{
				adapter: { name: adapter.name, version: adapter.version ?? null, packageName: adapter.packageName },
				level,
				summary: { tests: ids.length, pass, fail, xfail, xpass, xpassRelaxed: xpass_relaxed, skip, notRun: not_run },
				results: json_results
			},
			null,
			2
		)
	);
}

process.exit(fail || xpass || unknown_xfails.length || (not_run && !bailed) ? 1 : 0);
