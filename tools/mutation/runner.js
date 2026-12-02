/**
 * Runs tests of a slot in harness workers (tests/harness/worker.js, the same process the harness
 * runner uses), with a watchdog per test and an optional early stop.
 */
import { fork } from 'node:child_process';
import path from 'node:path';

/**
 * @typedef {{ id: string, dev: boolean, async: boolean, timeout: number }} PlannedTest
 * @typedef {{ id: string, modes: Record<string, 'pass' | 'fail'>, error?: string, harness?: 'timeout' | 'crash', duration: number }} TestOutcome
 */

/**
 * Runs `tests` (all with the same dev/async setting) sequentially in one worker; respawns the
 * worker after a crash or a watchdog kill. `onResult` returning true stops the run.
 * @param {object} o
 * @param {{ dir: string, adapter: string, worker: string }} o.slot
 * @param {PlannedTest[]} o.tests
 * @param {boolean} o.dev
 * @param {Record<string, string>} [o.env]
 * @param {(t: PlannedTest) => number} o.watchdog milliseconds allowed for a test
 * @param {(r: TestOutcome) => boolean | void} [o.onResult]
 * @returns {Promise<{ outcomes: TestOutcome[], stopped: boolean }>}
 */
export function runWorker({ slot, tests, dev, env = {}, watchdog, onResult }) {
	/** @type {TestOutcome[]} */
	const outcomes = [];
	let stopped = false;
	const done = new Set();

	/** @param {TestOutcome} r */
	const record = (r) => {
		if (done.has(r.id)) return;
		done.add(r.id);
		outcomes.push(r);
		if (onResult?.(r)) stopped = true;
	};

	/** @param {PlannedTest[]} queue */
	const spawn = (queue) =>
		new Promise((resolve) => {
			if (queue.length === 0 || stopped) return resolve(undefined);
			const by_id = new Map(queue.map((t) => [t.id, t]));
			const child = fork(slot.worker, [], {
				cwd: slot.dir,
				env: { ...process.env, ...env },
				stdio: ['ignore', 'ignore', 'ignore', 'ipc'],
				execArgv: ['--no-warnings=ExperimentalWarning', '--stack-trace-limit=50']
			});
			/** @type {string | null} */
			let current = null;
			let started = 0;
			/** @type {NodeJS.Timeout | undefined} */
			let timer;
			let finished = false;

			child.on('message', (/** @type {any} */ msg) => {
				if (msg.type === 'start') {
					current = msg.id;
					started = Date.now();
					clearTimeout(timer);
					const t = by_id.get(msg.id);
					timer = setTimeout(() => {
						if (current) record({ id: current, modes: {}, harness: 'timeout', duration: Date.now() - started });
						child.kill('SIGKILL');
					}, t ? watchdog(t) : 60000);
				} else if (msg.type === 'result') {
					clearTimeout(timer);
					/** @type {Record<string, 'pass' | 'fail'>} */
					const modes = {};
					let error;
					for (const r of msg.results) {
						modes[r.mode] = r.status;
						if (r.status === 'fail' && !error) error = r.error;
					}
					current = null;
					record({ id: msg.id, modes, error, duration: Date.now() - started });
					if (stopped) child.kill('SIGKILL');
				} else if (msg.type === 'done') {
					finished = true;
					clearTimeout(timer);
				}
			});
			child.on('error', () => {});
			child.on('exit', (code, signal) => {
				clearTimeout(timer);
				if (stopped || finished) return resolve(undefined);
				// a worker that exits before its first test (for example because the implementation
				// cannot be loaded) fails the test it was about to run
				const victim = current ?? (started === 0 ? queue.find((t) => !done.has(t.id))?.id : null);
				if (victim && !done.has(victim)) {
					record({ id: victim, modes: {}, harness: 'crash', error: `worker exited (${code}, ${signal})`, duration: started ? Date.now() - started : 0 });
				}
				resolve(spawn(queue.filter((t) => !done.has(t.id))));
			});
			child.send({
				type: 'run',
				adapter: slot.adapter,
				dev,
				verbose: false,
				tests: queue.map((t) => ({ id: t.id, dir: path.join(slot.dir, 'tests', 'suite', t.id) }))
			});
		});

	return spawn(tests).then(() => ({ outcomes, stopped }));
}

/**
 * Splits tests into the worker groups the harness uses (dev x async).
 * @param {PlannedTest[]} tests
 */
export function groups(tests) {
	/** @type {Map<string, PlannedTest[]>} */
	const map = new Map();
	for (const t of tests) {
		const key = `${t.dev ? 'dev' : 'prod'}-${t.async ? 'async' : 'sync'}`;
		if (!map.has(key)) map.set(key, []);
		/** @type {PlannedTest[]} */ (map.get(key)).push(t);
	}
	return [...map.values()];
}

/**
 * Runs all tests with `parallel` workers in one slot (tests of one worker group share a worker).
 * @param {object} o
 * @param {{ dir: string, adapter: string, worker: string }} o.slot
 * @param {PlannedTest[]} o.tests
 * @param {number} o.parallel
 * @param {Record<string, string>} [o.env]
 * @param {(t: PlannedTest) => number} o.watchdog
 * @param {(r: TestOutcome) => void} [o.onResult]
 */
export async function runAll({ slot, tests, parallel, env, watchdog, onResult }) {
	/** @type {Array<{ dev: boolean, tests: PlannedTest[] }>} */
	const chunks = [];
	const size = Math.max(20, Math.ceil(tests.length / parallel / 2));
	for (const g of groups(tests)) {
		for (let i = 0; i < g.length; i += size) chunks.push({ dev: g[0].dev, tests: g.slice(i, i + size) });
	}
	/** @type {TestOutcome[]} */
	const outcomes = [];
	let next = 0;
	const lane = async () => {
		while (next < chunks.length) {
			const c = chunks[next++];
			const r = await runWorker({ slot, tests: c.tests, dev: c.dev, env, watchdog, onResult });
			outcomes.push(...r.outcomes);
		}
	};
	await Promise.all(Array.from({ length: parallel }, lane));
	return outcomes;
}
