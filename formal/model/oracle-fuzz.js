#!/usr/bin/env node
// Checks the generated programs of the differential tester against the invariant oracle (oracle.js): in the model, and
// optionally in the pinned reference and in a checkout of svelte. Unlike fuzz.js, nothing is compared between the
// sides: each side is checked against the invariants by itself.
//
//   node formal/model/oracle-fuzz.js [--runs N] [--seed S] [--multi-root] [--svelte] [--head PATH] [--shrink K]
//                                    [--out FILE] [--keys a,b]
//   node formal/model/oracle-fuzz.js --show SEED [--multi-root] [--head PATH] [--shrink-key KEY [--shrink-side model|ref|head]]
//
//   --svelte      also run every program in the pinned reference (and in --head, if given)
//   --head PATH   path of a svelte checkout (its packages/svelte/src/internal/client/index.js is used)
//   --shrink K    shrink up to K programs per violation kind and side class, and print them
//   --out FILE    write the results as JSON

import { spawn, spawnSync } from 'node:child_process';
import { writeFileSync } from 'node:fs';
import { availableParallelism } from 'node:os';
import { fileURLToPath } from 'node:url';
import * as M from './reactivity.js';
import { oracleText } from './oracle.js';
import { runOracle, uncaught } from './oracle-run.js';
import { generate, print, wellScoped } from './program.js';

const STACK = '--stack-size=3900';
if (!process.execArgv.includes(STACK)) {
	const file = fileURLToPath(import.meta.url);
	const result = spawnSync(process.execPath, [STACK, file, ...process.argv.slice(2)], { stdio: 'inherit' });
	process.exit(result.status ?? 2);
}
process.on('uncaughtException', (error) => uncaught(error));
M.setUncaughtErrorHandler(uncaught);

const processFile = fileURLToPath(new URL('./oracle-process.js', import.meta.url));
const refRuntime = fileURLToPath(import.meta.resolve('svelte/internal/client'));

function parseArgs(argv) {
	const args = { runs: 1000, seed: 1, multiRoot: false, svelte: false, head: null, shrink: 0, out: null, show: null, shrinkKey: null, shrinkSide: 'model', keys: null };
	for (let i = 0; i < argv.length; i++) {
		const a = argv[i];
		if (a === '--runs') args.runs = Number(argv[++i]);
		else if (a === '--seed') args.seed = Number(argv[++i]);
		else if (a === '--multi-root') args.multiRoot = true;
		else if (a === '--svelte') args.svelte = true;
		else if (a === '--head') args.head = argv[++i];
		else if (a === '--shrink') args.shrink = Number(argv[++i]);
		else if (a === '--out') args.out = argv[++i];
		else if (a === '--show') args.show = Number(argv[++i]);
		else if (a === '--shrink-key') args.shrinkKey = argv[++i];
		else if (a === '--shrink-side') args.shrinkSide = argv[++i];
		else if (a === '--keys') args.keys = argv[++i].split(',');
		else throw new Error(`unknown argument ${a}`);
	}
	return args;
}
const args = parseArgs(process.argv.slice(2));
const headRuntime = args.head === null ? null : `${args.head.replace(/\/$/, '')}/packages/svelte/src/internal/client/index.js`;

const textOf = (program) => oracleText(print(program, 'model'));

// --- model

const modelR0 = {
	state: (v) => M.CreateState(v),
	get: (s) => M.Get(s),
	set: (s, v) => M.Set(s, v),
	derived: (f) => M.InitializeDerivedDeclarator(f),
	effect: (f) => M.CreateUserEffect(f),
	pre: (f) => M.CreatePreEffect(f),
	root: (f) => M.CreateEffectRoot(f),
	untrack: (f) => M.Untrack(f),
	flushSync: (f) => M.Flush(f)
};

async function runModel(program) {
	M.ResetAgent();
	for (const name of Object.keys(M.variants)) M.variants[name] = false;
	return runOracle(modelR0, textOf(program));
}

// --- svelte runtimes

function runProcess(runtime, texts) {
	return new Promise((resolve, reject) => {
		const child = spawn(process.execPath, [STACK, '--conditions=browser', processFile], {
			stdio: ['pipe', 'pipe', 'inherit'],
			env: { ...process.env, NODE_ENV: 'production' }
		});
		let out = '';
		child.stdout.setEncoding('utf8');
		child.stdout.on('data', (chunk) => (out += chunk));
		child.on('error', reject);
		child.on('close', (status) => {
			const results = out.split('\n').filter((line) => line !== '').map((line) => JSON.parse(line));
			if (results.length !== texts.length) reject(new Error(`process stopped (${status}) after ${results.length} of ${texts.length}`));
			else resolve(results);
		});
		child.stdin.end(JSON.stringify({ runtime, jobs: texts }));
	});
}

async function runSvelte(runtime, programs, size = 60) {
	const results = new Array(programs.length);
	let next = 0;
	const worker = async () => {
		while (next < programs.length) {
			const from = next;
			const part = programs.slice(from, (next += size));
			const out = await runProcess(runtime, part.map(textOf));
			out.forEach((r, k) => (results[from + k] = r));
		}
	};
	await Promise.all(Array.from({ length: Math.max(1, Math.min(6, availableParallelism() - 1)) }, worker));
	return results;
}

const keysOf = (result) => [...new Set(result.violations.map((v) => v.key))].sort();

// --- shrinking (as in fuzz.js)

function* candidates(program) {
	const clone = () => structuredClone(program);
	for (let i = 0; i < program.steps.length; i++) {
		const p = clone();
		p.steps.splice(i, 1);
		yield p;
	}
	for (let i = 0; i < program.deriveds.length; i++) {
		const p = clone();
		p.deriveds.splice(i, 1);
		yield p;
	}
	for (let i = 0; i < program.sources.length; i++) {
		if (program.sources[i] === 0) continue;
		const p = clone();
		p.sources[i] = 0;
		yield p;
	}
	if (program.roots.length > 1) {
		for (let k = 0; k < program.roots.length; k++) {
			if (program.steps.some((s) => s.t === 'destroy') || program.deriveds.some((d) => d.scope !== 'outer')) break;
			const p = clone();
			p.roots.splice(k, 1);
			yield p;
		}
	}
	const walk = (list, out) => {
		out.push(list);
		for (const s of list) {
			if (s.t === 'if') {
				walk(s.a, out);
				walk(s.b, out);
			} else if (s.t === 'untrack') walk(s.body, out);
			else if (s.t === 'effect') {
				walk(s.body, out);
				if (s.teardown !== null) walk(s.teardown, out);
			}
		}
		return out;
	};
	const listsOf = (p) => p.roots.flatMap((root) => walk(root.body, []));
	const lists = listsOf(program);
	for (let li = 0; li < lists.length; li++) {
		for (let i = 0; i < lists[li].length; i++) {
			const s = lists[li][i];
			const p = clone();
			listsOf(p)[li].splice(i, 1);
			yield p;
			if (s.t === 'effect' && s.teardown !== null) {
				const q = clone();
				listsOf(q)[li][i].teardown = null;
				yield q;
			}
			if (s.t === 'untrack' || s.t === 'if') {
				const q = clone();
				listsOf(q)[li].splice(i, 1, ...structuredClone(s.t === 'untrack' ? s.body : s.a));
				yield q;
				if (s.t === 'if') {
					const r = clone();
					listsOf(r)[li].splice(i, 1, ...structuredClone(s.b));
					yield r;
				}
			}
			if (s.t === 'effect' && s.kind === 'pre') {
				const q = clone();
				listsOf(q)[li][i].kind = 'user';
				yield q;
			}
		}
	}
}

const size = (program) => print(program, 'model').length;

/** Shrink a program while `holds` (async, on a list of programs, returning booleans) holds */
async function shrink(program, holds, batch = 1) {
	let current = program;
	for (;;) {
		const list = [...candidates(current)].filter(wellScoped).filter((p) => size(p) <= size(current));
		let smaller = null;
		for (let i = 0; i < list.length && smaller === null; i += batch) {
			const part = list.slice(i, i + batch);
			const ok = await holds(part);
			const k = ok.indexOf(true);
			if (k !== -1) smaller = part[k];
		}
		if (smaller === null) return current;
		current = smaller;
	}
}

function holdsOn(side, key) {
	if (side === 'model') return async (programs) => {
		const out = [];
		for (const p of programs) out.push(keysOf(await runModel(p)).includes(key));
		return out;
	};
	const runtime = side === 'ref' ? refRuntime : headRuntime;
	return async (programs) => (await runSvelte(runtime, programs, 12)).map((r) => keysOf(r).includes(key));
}

async function sides(program) {
	const model = await runModel(program);
	const [ref] = await runSvelte(refRuntime, [program]);
	const head = headRuntime === null ? null : (await runSvelte(headRuntime, [program]))[0];
	return { model, ref, head };
}

function describe(program, r) {
	const lines = [print(program, 'runes')];
	for (const [name, x] of Object.entries(r)) {
		if (x === null) continue;
		lines.push(`--- ${name}: ${keysOf(x).join(' ') || 'no violation'}`);
		for (const v of x.violations.slice(0, 8)) lines.push(`    ${v.key} ${v.detail}`);
		lines.push(`    trace: ${x.trace.join(' | ')}`);
	}
	return lines.join('\n');
}

if (args.show !== null) {
	let program = generate(args.show, args);
	if (args.shrinkKey !== null) program = await shrink(program, holdsOn(args.shrinkSide, args.shrinkKey), args.shrinkSide === 'model' ? 1 : 12);
	console.log(describe(program, await sides(program)));
	console.log(JSON.stringify(program));
	process.exit(0);
}

// --- bulk

const seeds = Array.from({ length: args.runs }, (_, i) => args.seed + i);
const programs = seeds.map((seed) => generate(seed, args));
const model = [];
for (const p of programs) model.push(await runModel(p));
const ref = args.svelte ? await runSvelte(refRuntime, programs) : null;
const head = args.svelte && headRuntime !== null ? await runSvelte(headRuntime, programs) : null;

/** per key: the seeds by class (M = model, R = reference, H = head) */
const table = new Map();
for (let i = 0; i < seeds.length; i++) {
	const m = new Set(keysOf(model[i]));
	const r = new Set(ref === null ? [] : keysOf(ref[i]));
	const h = new Set(head === null ? [] : keysOf(head[i]));
	for (const key of new Set([...m, ...r, ...h])) {
		const cls = `${m.has(key) ? 'M' : '-'}${ref === null ? '?' : r.has(key) ? 'R' : '-'}${head === null ? '?' : h.has(key) ? 'H' : '-'}`;
		if (!table.has(key)) table.set(key, new Map());
		const t = table.get(key);
		if (!t.has(cls)) t.set(cls, []);
		t.get(cls).push(seeds[i]);
	}
}

console.log(`${seeds.length} programs (seeds ${args.seed}..${args.seed + args.runs - 1})${args.multiRoot ? ', multi-root' : ''}`);
console.log(`programs with a violation: model ${model.filter((x) => x.violations.length > 0).length}` +
	(ref ? `, reference ${ref.filter((x) => x.violations.length > 0).length}` : '') +
	(head ? `, head ${head.filter((x) => x.violations.length > 0).length}` : ''));
for (const [key, t] of [...table].sort()) {
	console.log(`${key}`);
	for (const [cls, xs] of [...t].sort()) console.log(`  ${cls} ${xs.length}: ${xs.slice(0, 12).join(', ')}${xs.length > 12 ? ', ...' : ''}`);
}

const shrunk = [];
if (args.shrink > 0) {
	for (const [key, t] of [...table].sort()) {
		if (args.keys !== null && !args.keys.some((k) => key.startsWith(k))) continue;
		for (const [cls, xs] of [...t].sort()) {
			const side = cls[0] === 'M' ? 'model' : cls[1] === 'R' ? 'ref' : 'head';
			const picked = xs
				.map((seed) => ({ seed, program: programs[seed - args.seed] }))
				.sort((a, b) => size(a.program) - size(b.program))
				.slice(0, args.shrink);
			for (const { seed, program } of picked) {
				const small = await shrink(program, holdsOn(side, key), side === 'model' ? 1 : 12);
				const r = await sides(small);
				shrunk.push({ key, cls, seed, side, program: small, classes: { model: keysOf(r.model), ref: keysOf(r.ref), head: r.head && keysOf(r.head) } });
				console.log(`\n=== ${key} ${cls} seed ${seed}, shrunk on ${side}`);
				console.log(describe(small, r));
			}
		}
	}
}

if (args.out !== null) {
	const json = { args, table: Object.fromEntries([...table].map(([k, t]) => [k, Object.fromEntries(t)])), shrunk };
	writeFileSync(args.out, JSON.stringify(json, null, 1));
}
process.exit(0);
