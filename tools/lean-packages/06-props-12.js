#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-06-props-12) for `$inspect` and forks (inspect.fork),
 * from the Lean model formal/lean/SvelteAsync/Pkg06Props12*.lean (`svelte-model pkg-06-props-12`). Each program
 * is a component with `$inspect(...).with(callback)` and a list of inputs (updates, forks, commits, discards,
 * settlements of async work, `$inspect`s evaluated later); the model gives the calls of the callbacks that each
 * input causes, and the DOM after it.
 *
 *   node tools/lean-packages/06-props-12.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '06-props-12';
const OUT = process.env.PKG_OUT ?? path.join(ROOT, 'tests', 'suite', `90-formal-pkg-${KEY}`);
const MODEL = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const s = (/** @type {number} */ src) => ({ src });
const d = (/** @type {number} */ der) => ({ der });
const lit = (/** @type {number} */ n) => ({ lit: n });
const add = (/** @type {any} */ a, /** @type {any} */ b) => ({ add: [a, b] });
const ite = (/** @type {any} */ c, /** @type {any} */ a, /** @type {any} */ b) => ({ ite: [c, a, b] });

/** A batch is created at time (position of its input) + 1; `commit` and `discard` name a fork by its time. */
const update = (/** @type {number[][]} */ ...w) => ({ update: w });
const fork = (/** @type {number[][]} */ ...w) => ({ fork: w });
const commit = (/** @type {number} */ t) => ({ commit: t });
const discard = (/** @type {number} */ t) => ({ discard: t });
const resolve = (/** @type {number} */ j, /** @type {number} */ req) => ({ resolve: [j, req, 1000 * (j + 1) + req] });
const inspect = (/** @type {any[]} */ ...e) => ({ inspect: e });

/** @type {Record<string, any>} */
const PROGRAMS = {
	discard: {
		description: 'a fork that writes inspected state, directly and through a derived, calls no callback when it is created, while unrelated and related writes are flushed, and when it is discarded',
		sources: [0, 0, 0],
		deriveds: [add(s(0), lit(10))],
		inspects: [[s(0), s(1)], [d(0)]],
		inputs: [fork([0, 5], [1, 6]), update([2, 1]), update([1, 2]), discard(1), update([2, 3]), update([0, 1]), commit(1)]
	},
	commit: {
		description: 'committing a fork calls each callback that depends on a changed state once, with all writes of the fork applied; an update calls it for every write',
		sources: [0, 0, 0],
		deriveds: [add(s(0), s(1)), ite(s(0), lit(1), lit(0))],
		inspects: [[s(0), s(1)], [d(0)], [d(1)], [s(2)]],
		inputs: [fork([0, 1], [1, 2], [0, 3]), update([2, 1]), commit(1), update([0, 4], [1, 5], [0, 6]), fork([0, 7]), commit(5)]
	},
	async: {
		description: 'the callback is called by commit() while async work of the fork is pending, and not when the work settles',
		sources: [0, 0],
		asyncs: [s(0)],
		inspects: [[s(0)]],
		inputs: [resolve(0, 0), fork([0, 5]), update([1, 1]), commit(2), resolve(0, 5), fork([0, 6]), resolve(0, 6), update([1, 2]), commit(6)]
	},
	'pending-update': {
		description: 'an update whose async work is pending calls the callback at once, a fork created meanwhile does not, and settling calls nothing',
		sources: [0, 0],
		asyncs: [s(0)],
		inspects: [[s(0), s(1)]],
		inputs: [resolve(0, 0), update([0, 1]), fork([1, 5]), resolve(0, 1), commit(3), update([0, 2]), fork([0, 3]), discard(7), resolve(0, 2)]
	},
	superseded: {
		description: 'committing a fork calls the callback only for the writes that no later update has replaced',
		sources: [0, 0],
		inspects: [[s(0)], [s(1)]],
		inputs: [fork([0, 1], [1, 1]), update([0, 2]), commit(1), fork([0, 3]), update([0, 4]), commit(4)]
	},
	'two-forks': {
		description: 'two forks of the same state, committed in the order of their creation and in the other order, and one discarded and one committed',
		sources: [0],
		inspects: [[s(0)]],
		inputs: [fork([0, 1]), fork([0, 2]), commit(1), commit(2), fork([0, 3]), fork([0, 4]), commit(6), commit(5), fork([0, 5]), fork([0, 6]), discard(9), commit(10)]
	},
	unchanged: {
		description: 'writes that leave the state unchanged call no callback when their fork is committed, and do not replace the write of an earlier fork',
		sources: [1, 0],
		deriveds: [ite(s(0), lit(1), lit(0))],
		inspects: [[s(0)], [d(0)], [s(1)]],
		inputs: [fork([0, 1]), commit(1), fork([0, 2]), commit(3), fork([1, 5]), update([1, 0]), commit(5)]
	},
	// sec-annex-f-inspect-fork-same-value: an expected failure
	'defect-same-value': {
		spec: 'inspect.unchanged',
		description: 'committing a fork calls no callback if the state already has the value written in the fork',
		sources: [0],
		inspects: [[s(0)]],
		inputs: [fork([0, 1]), fork([0, 1]), commit(1), commit(2)]
	},
	late: {
		description: 'an $inspect evaluated while a fork is pending shows the state outside the fork, and follows the state that it reads after each call',
		sources: [0, 1, 2],
		inspects: [[ite(s(0), s(1), s(2))]],
		inputs: [fork([0, 1], [1, 5]), inspect(s(0), s(1)), update([2, 3]), commit(1), update([2, 4]), update([1, 6]), fork([2, 7]), commit(7)]
	}
};

/** Deterministic pseudo-random numbers. @param {number} seed */
function rng(seed) {
	let x = seed * 2654435761 + 1;
	return (/** @type {number} */ n) => {
		x = (Math.imul(x, 1103515245) + 12345) >>> 0;
		return Math.floor((x / 2 ** 32) * n);
	};
}

/** A program with random inputs; every write has a new value. @param {number} seed */
function randomProgram(seed) {
	const r = rng(seed);
	const inputs = [];
	const forks = [];
	let value = 1;
	const writes = () => Array.from({ length: 1 + r(2) }, () => [r(3), value++]);
	for (let i = 0; i < 14; i++) {
		const k = r(7);
		if (k < 2) inputs.push(update(...writes()));
		else if (k < 4 || forks.length === 0) {
			forks.push(i + 1);
			inputs.push(fork(...writes()));
		} else {
			const [t] = forks.splice(r(forks.length), 1);
			inputs.push(k < 6 ? commit(t) : discard(t));
		}
	}
	return {
		description: 'random updates, forks, commits and discards',
		sources: [0, 0, 0],
		deriveds: [add(s(0), s(1)), ite(s(1), lit(1), lit(0))],
		inspects: [[s(0)], [d(0)], [d(1)], [ite(s(2), s(0), s(1))]],
		inputs
	};
}

/**
 * The same with an async expression that reads the first source: its work is settled at random times, in any
 * order, also after `commit()`. Every write has a new value. @param {number} seed
 */
function randomAsyncProgram(seed) {
	const r = rng(seed + 1000);
	/** @type {any[]} */
	const inputs = [resolve(0, 0)];
	const forks = [];
	/** the values written to source 0, whose requests are not settled yet @type {number[]} */
	const requests = [];
	let value = 1;
	const writes = () =>
		Array.from({ length: 1 + r(2) }, () => {
			const w = [r(2), value++];
			if (w[0] === 0) requests.push(w[1]);
			return w;
		});
	for (let i = 1; i < 16; i++) {
		const k = r(9);
		if (k < 2) inputs.push(update(...writes()));
		else if (k < 4) {
			forks.push(i + 1);
			inputs.push(fork(...writes()));
		} else if (k < 7 && forks.length > 0) {
			const [t] = forks.splice(r(forks.length), 1);
			inputs.push(k < 6 ? commit(t) : discard(t));
		} else if (requests.length > 0) inputs.push(resolve(0, requests.splice(r(requests.length), 1)[0]));
		else inputs.push(update(...writes()));
	}
	return {
		description: 'random updates, forks, commits, discards and settlements of async work',
		sources: [0, 0],
		deriveds: [add(s(0), s(1))],
		asyncs: [s(0)],
		inspects: [[s(0)], [d(0)], [s(1), s(0)]],
		inputs
	};
}

const seeds = process.env.PKG_SEEDS ? Array.from({ length: Number(process.env.PKG_SEEDS) }, (_, i) => i) : [1, 2, 3];
for (const seed of seeds) {
	PROGRAMS[`random-${seed}`] = randomProgram(seed);
	PROGRAMS[`random-async-${seed}`] = randomAsyncProgram(seed);
}

/** The JavaScript source of an expression. @param {any} e @returns {string} */
function js(e) {
	if ('src' in e) return `s${e.src}`;
	if ('der' in e) return `d${e.der}`;
	if ('lit' in e) return String(e.lit);
	if ('add' in e) return `(${e.add.map(js).join(' + ')})`;
	return `(${js(e.ite[0])} ? ${js(e.ite[1])} : ${js(e.ite[2])})`;
}

/** @param {string} name */
const global = (name) => `__formal_pkg_06_props_12_${name.replaceAll('-', '_')}`;

/** @param {string} name @param {any} p */
function source(name, p) {
	/** @type {any[][]} */
	const late = p.inputs.filter((/** @type {any} */ i) => i.inspect).map((/** @type {any} */ i) => i.inspect);
	const n = p.inspects.length;
	const call = (/** @type {any[]} */ es, /** @type {number} */ id) =>
		`$inspect(${es.map(js).join(', ')}).with((type, ...values) => console.log(${id}, type, ...values));`;
	return [
		'<script>',
		"\timport { fork } from 'svelte';",
		'',
		...p.sources.map((/** @type {number} */ v, /** @type {number} */ i) => `\tlet s${i} = $state(${v});`),
		...(p.deriveds ?? []).map((/** @type {any} */ e, /** @type {number} */ i) => `\tlet d${i} = $derived(${js(e)});`),
		'',
		...p.inspects.map((/** @type {any[]} */ es, /** @type {number} */ i) => `\t${call(es, i)}`),
		'',
		...(p.asyncs
			? [
					'\t// the evaluations of the async expressions: [expression, request], and the promise',
					'\tconst calls = [];',
					'\tconst q = (id, request) => new Promise((resolve) => calls.push({ key: [id, request], resolve }));',
					''
				]
			: []),
		'\tfunction write(writes) {',
		'\t\tfor (const [i, v] of writes) {',
		...p.sources.map((/** @type {number} */ _, /** @type {number} */ i) => `\t\t\tif (i === ${i}) s${i} = v;`),
		'\t\t}',
		'\t}',
		'',
		`\tglobalThis.${global(name)} = {`,
		...(p.asyncs ? ['\t\tcalls,'] : []),
		'\t\twrite,',
		'\t\tfork: (writes) => fork(() => write(writes)),',
		`\t\tinspects: [${late.map((es, i) => `() => $effect.root(() => { ${call(es, n + i)} })`).join(', ')}]`,
		'\t};',
		'</script>',
		'',
		p.sources.map((/** @type {number} */ _, /** @type {number} */ i) => `<b>{s${i}}</b>`).join('') +
			(p.asyncs ?? []).map((/** @type {any} */ e, /** @type {number} */ i) => `<u>{await q(${i}, ${js(e)})}</u>`).join(''),
		''
	].join('\n');
}

/** @param {any} p @param {any} o */
function expected(p, o) {
	const html = (o.dom ?? [])
		.map((/** @type {number} */ v, /** @type {number} */ i) => (i < p.sources.length ? `<b>${v}</b>` : `<u>${v}</u>`))
		.join('');
	return { calls: o.calls, html };
}

/** @param {string} name @param {any} p @param {any} res */
function test(name, p, res) {
	let late = 0;
	const steps = res.steps.map((/** @type {any} */ o, /** @type {number} */ i) => {
		const input = p.inputs[i];
		return JSON.stringify({ ...(input.inspect ? { inspect: late++ } : input), ...expected(p, o) });
	});
	return `// Generated by tools/lean-packages/${KEY}.js from the Lean model of $inspect and forks
// (formal/lean/SvelteAsync/Pkg06Props12*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * After the mount and after each input: the calls \`[number of the $inspect, type, ...values]\` that it causes
 * before it returns (nothing is called later), and the DOM after the flush. Updates and forks are lists of writes
 * \`[source, value]\`; \`commit\` and \`discard\` name the fork made by the input with that number, from 1.
 */
const mount = ${JSON.stringify(expected(p, res.mount))};
const steps = [
${steps.map((/** @type {string} */ x) => `\t${x}`).join(',\n')}
];

/** The order of the calls of different $inspects is implementation-defined. */
const order = (calls) => calls.toSorted((a, b) => a[0] - b[0]);

export default defineTest({
	spec: ['${p.spec ?? 'inspect.fork'}'],
	description: ${JSON.stringify(`${p.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true, experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const api = globalThis.${global(name)};
		const forks = {};
		const check = async (label, expected) => {
			assert.deepEqual(order(logs.splice(0)), order(expected.calls), label + ': calls');
			for (let k = 0; k < 8; k++) await tick();
			assert.deepEqual(logs.splice(0), [], label + ': calls after the input');
			assert.htmlEqual(target.innerHTML, expected.html, label + ': DOM');
		};
		await check('mount', mount);
		for (const [n, step] of steps.entries()) {
			if (step.update) api.write(step.update);
			else if (step.fork) forks[n + 1] = api.fork(step.fork);
			else if (step.commit) forks[step.commit].commit().catch(() => {});
			else if (step.discard) forks[step.discard].discard();
			else if (step.resolve) {
				const [id, request, value] = step.resolve;
				for (const call of api.calls) if (String(call.key) === String([id, request])) call.resolve(value);
			} else api.inspects[step.inspect]();
			await check('input ' + (n + 1), step);
		}
	}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
const names = Object.keys(PROGRAMS);
const results = JSON.parse(
	execFileSync(MODEL, [`pkg-${KEY}`], {
		input: JSON.stringify(
			names.map((name) => {
				const p = PROGRAMS[name];
				const nodes = [
					...p.sources.map((/** @type {number} */ _, /** @type {number} */ i) => ({ src: i })),
					...(p.asyncs ?? []).map((/** @type {any} */ _, /** @type {number} */ i) => ({ async: i }))
				];
				return { ...p, nodes };
			})
		),
		encoding: 'utf8',
		maxBuffer: 1 << 28
	})
);
for (const [i, name] of names.entries()) {
	files.set(`${name}/main.svelte`, source(name, PROGRAMS[name]));
	files.set(`${name}/test.js`, test(name, PROGRAMS[name], results[i]));
}

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${names.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${names.length} tests`);
}
