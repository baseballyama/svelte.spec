#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-render-motion from the Lean model of
// transitions on the fake clock (formal/lean/SvelteRender/Motion*.lean, Annex D.6,
// spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion).
//
//   node tools/gen-lean-render-motion-tests.js [--seed 1] [--count 40] [--model "<command>"] [--check]
//
// Two families. lib-NNN (count/2 tests) call `fade`, `fly`, `scale`, `blur` of svelte/transition
// or `flip` of svelte/animate on an element with given computed opacity, transform origin, client
// size and zoom, and compare the numbers of the declarations that `css` returns at six progress
// values (and for `flip` the argument of the duration function) with the model, rounded to 4
// places. motion-NNN (count tests): each test is a template of elements with `transition:`, `in:` and `out:` directives (local or
// global, with delays, durations, easing functions, `css` and `tick`) inside nested `#if` blocks,
// and a scenario of flushes that toggle the conditions at chosen clock times. The model
// (`svelte-model motion`) gives the animation frames to run (every start and end of a run, and the
// times of the scenario), the elements in the document, the `inert` elements and the elements with
// transition styles after each step, and the log of each element: calls of its transition
// functions, transition events and `tick` calls with their progress. The test compares them with
// the reference implementation. `tick` calls at a clock time at which a run of the same element
// starts are left out on both sides (whether a frame at that time calls `tick` is not modelled),
// and the entries of one element at one clock time are compared as a sorted list. Calls of the
// transition function of an `out:` outro that follows an aborted outro of the same element are left
// out on both sides (implementation-defined, Annex E). Some templates have elements at the top
// level of the component: their intros play at `mount` (client mode) and not at `hydrate`, whose
// intro option defaults to false, so the model is run once for each mode. The tests install an
// `inert` property that reflects the `inert` attribute (jsdom has none; Annex E,
// transition.outro.inert). Scenarios whose times are not integers (the harness's Web Animations
// polyfill rounds durations), whose rounded progress could depend on floating point, or in which
// two runs start or finish at the same time in an animation frame (their order is that of the
// animations of the polyfill) are not written, nor are scenarios in which a run whose delay ends during an animation
// frame replaces a run that plays (the polyfill gives it the progress of that run at the previous
// frame). Reversals of playing runs by runs without delay, which start in the flush, are written.

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const outDir = path.join(root, 'tests/suite/90-formal-render-motion');

const args = process.argv.slice(2);
const opt = (name, dflt) => {
	const i = args.indexOf('--' + name);
	return i >= 0 ? args[i + 1] : dflt;
};
const seed = Number(opt('seed', '1'));
const count = Number(opt('count', '40'));
const model = opt('model', path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' motion');
const check = args.includes('--check');

/** mulberry32 */
function rngOf(s) {
	let a = s >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		chance: (p) => next() < p
	};
}

function runModel(input) {
	const out = execSync(model, { input: JSON.stringify(input), encoding: 'utf8', shell: '/bin/sh', cwd: root });
	return JSON.parse(out);
}

/* ------------------------------------------------------------------ numbers */

/** "n/d" or "n" as [BigInt num, BigInt den]. */
function ratOf(s) {
	const [n, d] = String(s).split('/');
	return [BigInt(n), BigInt(d ?? '1')];
}

/**
 * The String of Math.round(q * 10000) / 10000 in JavaScript for the exact rational q, or null when
 * q * 10000 is within 1e-6 of a half-integer (floating point could round either way).
 */
function round4(s) {
	const [n, d] = ratOf(s);
	const x = n * 10000n; // q * 10000 = x / d
	// floor(x/d + 1/2) = floor((2x + d) / 2d)
	const num = 2n * x + d;
	const den = 2n * d;
	let r = num / den;
	if (num % den !== 0n && (num < 0n) !== (den < 0n)) r -= 1n;
	// distance of x/d from the half-integer r - 1/2 and r + 1/2, scaled
	const frac = num - r * den; // in [0, den): position within [r - 1/2, r + 1/2)
	const margin = frac < den - frac ? frac : den - frac;
	if (margin * 1000000n < den) return null;
	if (r === 0n) return '0';
	const neg = r < 0n;
	const a = neg ? -r : r;
	const ip = a / 10000n;
	let fp = String(a % 10000n).padStart(4, '0').replace(/0+$/, '');
	return (neg ? '-' : '') + String(ip) + (fp ? '.' + fp : '');
}

const isInt = (s) => !String(s).includes('/');

/* ------------------------------------------------------------------ scenarios */

const EASINGS = ['linear', 'linear', 'linear', 'cubicOut', 'quadIn', 'cubicInOut'];

function genScenario(rng) {
	// a quick scenario toggles conditions while runs play, with the linear easing, so that runs
	// are reversed at integer times (a reversed run lasts duration × progress)
	const quick = rng.chance(0.4);
	const cfgs = [];
	let nextEl = 1;
	let nextBlk = 0;
	const dirKinds = [
		[['transition']],
		[['transition']],
		[['in']],
		[['out']],
		[['in', 'out']],
		[]
	];
	const mkDirs = () => {
		const kinds = rng.pick(dirKinds)[0] ?? [];
		return kinds.map((k) => {
			const cfg = cfgs.length;
			cfgs.push({
				delay: rng.pick([0, 0, 0, 0, 20, 30, 50]),
				duration: rng.pick([0, 60, 80, 100, 100, 120, 150, 200, 240]),
				easing: quick ? 'linear' : rng.pick(EASINGS),
				css: rng.chance(0.85),
				tick: rng.chance(0.85)
			});
			return { kind: k, in: k !== 'out', out: k !== 'in', global: rng.chance(0.3), cfg };
		});
	};
	const mkEl = (depth) => {
		const kids = [];
		if (depth < 2 && rng.chance(0.3)) kids.push(mkIf(depth + 1));
		return { el: nextEl++, dirs: mkDirs(), kids };
	};
	const mkIf = (depth) => {
		const id = nextBlk++;
		const kids = [mkEl(depth)];
		if (rng.chance(0.4)) kids.push(mkEl(depth));
		if (depth < 2 && rng.chance(0.4)) kids.push(mkIf(depth + 1));
		return { if: id, var: id, kids };
	};
	const prog = [mkIf(0)];
	if (rng.chance(0.3)) prog.push(mkIf(0));
	// an element at the top level of the component, outside any block
	if (rng.chance(0.25)) prog.unshift(mkEl(1));
	const nvars = nextBlk;
	const vals = Array(nvars).fill(false);
	const steps = [];
	let t = 0;
	const nsteps = rng.int(3, 7);
	for (let i = 0; i < nsteps; i++) {
		// inner conditions are toggled more rarely than the outer ones
		const v = rng.chance(0.6) ? 0 : rng.int(0, nvars - 1);
		vals[v] = !vals[v];
		steps.push({ set: [v, vals[v]] });
		t += quick ? rng.int(5, 90) : rng.int(5, 260);
		steps.push({ until: t });
	}
	steps.push({ until: t + 1000 });
	return { prog, cfgs, steps };
}

/** Whether the scenario is outside what the generated tests can compare (see the header). */
function rejected(sc, out) {
	if (out.error) return 'error ' + out.error;
	for (const op of out.ops) if (op.tick !== undefined && !isInt(op.tick)) return 'non-integer time';
	const seen = new Map();
	for (const [run, , time, cpPlays, flush] of out.dues) {
		// the polyfill updates the animations of a frame one after the other, so a run whose delay
		// ends in a frame reads the progress of an older counterpart from the previous frame; a run
		// without delay starts in the flush, after the frame has updated its counterpart
		if (cpPlays && !flush) return 'delayed reversal';
		// runs without delay start in the flush that requests them, each from its own counterpart,
		// so their order does not matter
		if (flush) continue;
		const k = String(time);
		if (seen.has(k) && seen.get(k) !== run) return 'two runs due at ' + k;
		seen.set(k, run);
	}
	for (const [, , e] of out.logs) if (Array.isArray(e) && round4(e[1]) === null) return 'rounding';
	// a condition that changes inside a branch being removed (not modelled)
	const parent = new Map();
	const walk = (nodes, blk) => {
		for (const n of nodes) {
			if (n.if !== undefined) {
				parent.set(n.if, blk);
				walk(n.kids, n.if);
			} else walk(n.kids, blk);
		}
	};
	walk(sc.prog, null);
	let prevBlocks = [];
	for (const op of out.ops) {
		if (op.set) {
			const states = new Map(prevBlocks);
			for (let b = parent.get(op.set[0]); b !== null && b !== undefined; b = parent.get(b))
				if (states.get(b) === 'leaving') return 'update inside a branch being removed';
		}
		prevBlocks = op.blocks;
	}
	// nothing happens
	if (!out.logs.some(([, , e]) => e === 'introstart' || e === 'outrostart')) return 'no transition';
	return null;
}

/* ------------------------------------------------------------------ requirements */

function requirements(sc, out, outH) {
	const reqs = new Set(['transition.events', 'transition.outro.wait']);
	const dirs = [];
	const walk = (nodes, depth) => {
		for (const n of nodes) {
			if (n.el !== undefined) {
				for (const d of n.dirs) dirs.push({ ...d, depth });
				walk(n.kids, depth);
			} else walk(n.kids, depth + 1);
		}
	};
	walk(sc.prog, 0);
	const cfgOf = (d) => sc.cfgs[d.cfg];
	if (dirs.some((d) => d.global)) reqs.add('transition.intro.global').add('transition.outro.global');
	if (dirs.some((d) => !d.global && (d.depth > 1 || (d.depth === 0 && d.in))))
		reqs.add('transition.intro.local').add('transition.outro.local');
	if (dirs.some((d) => d.depth === 0 && d.in))
		reqs.add('transition.intro.mount-option').add('transition.intro.hydrate-option');
	if (dirs.some((d) => d.kind === 'in')) reqs.add('transition.outro.in-only');
	if (dirs.some((d) => d.kind === 'in' || d.kind === 'out')) reqs.add('transition.direction');
	if (dirs.some((d) => cfgOf(d).delay > 0)) reqs.add('transition.run.delay');
	if (dirs.some((d) => cfgOf(d).tick)) reqs.add('transition.run.tick');
	if (dirs.some((d) => cfgOf(d).easing !== 'linear' && cfgOf(d).tick)) reqs.add('transition.run.easing');
	if (dirs.some((d) => cfgOf(d).duration === 0 && cfgOf(d).delay === 0)) reqs.add('transition.run.zero');
	if (out.ops.some((op) => op.inert.length)) reqs.add('transition.outro.inert');
	// reversals: runs of a bidirectional manager that replace a run of the same manager that had
	// not finished when they were requested (from the runs of the model)
	for (const o of [out, outH]) {
		for (const [, intro, reverses] of o.runs) {
			if (reverses && !intro) reqs.add('transition.reverse.intro-to-outro');
			if (reverses && intro) reqs.add('transition.reverse.outro-to-intro');
		}
		// block states before and after each flush: a branch removed at once (TransitionsOf
		// empty) or selected again while it is being removed
		let prev = new Map();
		for (const op of o.ops) {
			if (op.set) {
				for (const [b, st] of op.blocks) {
					if (prev.get(b) === 'on' && st === 'off') reqs.add('transition.outro.immediate');
					if (prev.get(b) === 'leaving' && st === 'on') reqs.add('transition.outro.resume');
				}
			}
			prev = new Map(op.blocks);
		}
		if (o.runs.some(([, , reverses]) => reverses)) reqs.add('transition.fn.reuse');
	}
	return [...reqs].sort();
}

/* ------------------------------------------------------------------ files */

function component(sc) {
	const lines = [];
	lines.push('<script>');
	lines.push("\timport { installInert } from './inert.js';");
	const easings = [...new Set(sc.cfgs.map((c) => c.easing))].sort();
	lines.push(`\timport { ${easings.join(', ')} } from 'svelte/easing';`);
	lines.push('');
	const nvars = Math.max(...collectBlocks(sc.prog).map((b) => b.var)) + 1;
	lines.push('');
	lines.push('\tinstallInert();');
	lines.push('');
	for (let v = 0; v < nvars; v++) lines.push(`\tlet v${v} = $state(false);`);
	lines.push('');
	lines.push('\t/** @param {Element} node @param {string} what */');
	lines.push('\tconst log = (node, what) => console.log(`${node.id}@${performance.now()}:${what}`);');
	lines.push('\t/** @param {number} t */');
	lines.push('\tconst r = (t) => Math.round(t * 10000) / 10000;');
	sc.cfgs.forEach((c, i) => {
		const props = [`delay: ${c.delay}`, `duration: ${c.duration}`, `easing: ${c.easing}`];
		if (c.css) props.push('css: (t) => `opacity: ${t}`');
		if (c.tick) props.push("tick: (t) => log(node, 'tick ' + r(t))");
		lines.push('');
		lines.push('\t/** @param {Element} node */');
		lines.push(`\tfunction t${i}(node) {`);
		lines.push(`\t\tlog(node, 'call');`);
		lines.push(`\t\treturn { ${props.join(', ')} };`);
		lines.push('\t}');
	});
	lines.push('</script>');
	lines.push('');
	for (let v = 0; v < nvars; v++) lines.push(`<button onclick={() => (v${v} = !v${v})}>v${v}</button>`);
	lines.push('');
	lines.push('<output>');
	const emit = (nodes, ind) => {
		for (const n of nodes) {
			if (n.if !== undefined) {
				lines.push(`${ind}{#if v${n.var}}`);
				emit(n.kids, ind + '\t');
				lines.push(`${ind}{/if}`);
			} else {
				const ds = n.dirs.map((d) => `${d.kind}:t${d.cfg}${d.global ? '|global' : ''}`);
				const evs = ['introstart', 'introend', 'outrostart', 'outroend'].map(
					(e) => `on${e}={(e) => log(e.currentTarget, '${e}')}`
				);
				const attrs = [`id="e${n.el}"`, ...ds, ...(n.dirs.length ? evs : [])].join(' ');
				if (n.kids.length === 0) lines.push(`${ind}<p ${attrs}>${n.el}</p>`);
				else {
					lines.push(`${ind}<div ${attrs}>`);
					emit(n.kids, ind + '\t');
					lines.push(`${ind}</div>`);
				}
			}
		}
	};
	emit(sc.prog, '\t');
	lines.push('</output>');
	return lines.join('\n') + '\n';
}

function collectBlocks(nodes, acc = []) {
	for (const n of nodes) {
		if (n.if !== undefined) acc.push(n);
		collectBlocks(n.kids, acc);
	}
	return acc;
}

function collectEls(nodes, acc = []) {
	for (const n of nodes) {
		if (n.el !== undefined) acc.push(n.el);
		collectEls(n.kids, acc);
	}
	return acc;
}

/** The expected log: per element, per clock time, the sorted entries (start-time ticks left out,
 *  and calls at the request of an `out:` outro that reuses the configuration of an aborted one). */
function expectedLog(out) {
	const starts = new Set(out.starts.map(([el, t]) => `${el}@${t}`));
	const reuses = new Set(out.reuses.map(([el, t]) => `${el}@${t}`));
	const res = {};
	for (const [el, t, e] of out.logs) {
		const entry = Array.isArray(e) ? 'tick ' + round4(e[1]) : e;
		if (Array.isArray(e) && starts.has(`${el}@${t}`)) continue;
		if (e === 'call' && reuses.has(`${el}@${t}`)) continue;
		const key = 'e' + el;
		res[key] ??= [];
		const last = res[key].at(-1);
		if (last && last[0] === Number(t)) last[1].push(entry);
		else res[key].push([Number(t), [entry]]);
	}
	for (const k in res) for (const g of res[k]) g[1].sort();
	return res;
}

/** Elements with separate `in:` and `out:` directives that both have `css`: when one of their
 *  runs is cancelled, the polyfill clears the property that the other run also sets, which a
 *  browser does not do, so their transition styles are not compared. */
function ambiguousEls(sc, nodes = sc.prog, acc = []) {
	for (const n of nodes) {
		if (n.el !== undefined && n.dirs.filter((d) => d.kind !== 'transition' && sc.cfgs[d.cfg].css).length > 1) acc.push(n.el);
		ambiguousEls(sc, n.kids, acc);
	}
	return acc;
}

/** The expectations of one run of the model (one mode). */
function expectations(sc, out) {
	const amb = new Set(ambiguousEls(sc));
	const ops = out.ops.map((op) =>
		op.set
			? { set: op.set[0], present: op.present, inert: op.inert, styled: op.styled.filter((e) => !amb.has(e)) }
			: { tick: Number(op.tick), present: op.present, inert: op.inert, styled: op.styled.filter((e) => !amb.has(e)) }
	);
	const starts = [...new Set(out.starts.map(([el, t]) => `e${el}@${t}`))].sort();
	const reuses = [...new Set(out.reuses.map(([el, t]) => `e${el}@${t}`))].sort();
	return { ops, expected: expectedLog(out), starts, reuses };
}

function testFile(sc, out, outH, label) {
	const els = collectEls(sc.prog);
	const amb = new Set(ambiguousEls(sc));
	const client = JSON.stringify(expectations(sc, out));
	const hydrate = JSON.stringify(expectations(sc, outH));
	return `// Generated by tools/gen-lean-render-motion-tests.js from the Lean model of transitions
// (formal/lean/SvelteRender/MotionMachine.lean, Annex D.6). Do not edit: regenerate.
import { defineTest } from '#harness';
import { uninstallInert } from './inert.js';

/** Per mode (\`hydrate\` plays no intro of the initial content, transition.intro.hydrate-option):
 *  \`ops\`, the scenario: a flush that toggles condition \`set\`, or an animation frame at clock
 *  time \`tick\`; after each, the elements in the document, the inert elements and the elements
 *  with transition styles, as the model computes them (sec-annex-d-render-motion); \`expected\`,
 *  the log of each element: [clock time, sorted entries]; \`starts\`, the clock times at which runs
 *  start, per element (their \`tick\` calls are not compared); \`reuses\`, the requests of \`out:\`
 *  outros that follow an aborted outro of the same element (whether they call the transition
 *  function is implementation-defined, Annex E: their calls are not compared). */
const client = ${client};
const hydrate = ${hydrate === client ? 'client' : hydrate};

const ids = ${JSON.stringify([...els].sort((a, b) => a - b))};

/** Elements whose transition styles are not compared (see the generator). */
const unstyled = ${JSON.stringify([...amb].sort((a, b) => a - b))};

export default defineTest({
	spec: ${JSON.stringify(requirements(sc, out, outH))},
	description: 'Intros, outros, reversals and removals of transitions in nested if blocks on the fake clock follow the model (generated from the Lean model, seed ${label})',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, raf, logs, mode }) {
		const { ops, expected } = mode === 'hydrate' ? hydrate : client;
		const starts = new Set((mode === 'hydrate' ? hydrate : client).starts);
		const reuses = new Set((mode === 'hydrate' ? hydrate : client).reuses);
		try {
			const buttons = target.querySelectorAll('button');
			const [output] = target.querySelectorAll('output');
			for (let i = 0; i < ops.length; i++) {
				const op = ops[i];
				if (op.set !== undefined) {
					buttons[op.set].click();
					flushSync();
				} else raf.tick(op.tick);
				const at = 'step ' + i + ' (' + JSON.stringify(op.set !== undefined ? { set: op.set } : { tick: op.tick }) + ')';
				const present = ids.filter((id) => output.querySelector('#e' + id));
				assert.deepEqual(present, op.present, at + ': elements in the document');
				const els = present.map((id) => /** @type {HTMLElement} */ (output.querySelector('#e' + id)));
				assert.deepEqual(present.filter((_, k) => els[k].inert === true), op.inert, at + ': inert elements');
				assert.deepEqual(
					present.filter((id, k) => !unstyled.includes(id) && els[k].style.opacity !== ''),
					op.styled,
					at + ': elements with transition styles'
				);
			}
			/** @type {Record<string, [number, string[]][]>} */
			const actual = {};
			for (const line of logs) {
				const m = /^(e\\d+)@([\\d.]+):(.*)$/.exec(String(line));
				if (!m) continue;
				const [, el, time, entry] = m;
				if (entry.startsWith('tick ') && starts.has(el + '@' + time)) continue;
				if (entry === 'call' && reuses.has(el + '@' + time)) continue;
				actual[el] ??= [];
				const last = actual[el].at(-1);
				if (last && last[0] === Number(time)) last[1].push(entry);
				else actual[el].push([Number(time), [entry]]);
			}
			for (const k in actual) for (const g of actual[k]) g[1].sort();
			assert.deepEqual(actual, expected);
		} finally {
			uninstallInert();
		}
	}
});
`;
}

/** The \`inert\` property that the motion tests install (as tests/suite/13-transitions/outro-inert). */
const INERT_JS = `// jsdom does not implement the inert IDL attribute. installInert() installs one that reflects the
// inert content attribute, as HTML specifies, so that the test runs in a host that implements
// inert (Annex E leaves the value in other hosts implementation-defined). uninstallInert()
// removes it again; it may be called from another copy of this module.

const MARK = Symbol.for('conformance-suite.inert-polyfill');

export function installInert() {
	if (typeof HTMLElement === 'undefined' || 'inert' in HTMLElement.prototype) return;
	Object.defineProperty(HTMLElement.prototype, 'inert', {
		configurable: true,
		get() {
			return this.hasAttribute('inert');
		},
		set(value) {
			this.toggleAttribute('inert', !!value);
		}
	});
	/** @type {any} */ (HTMLElement.prototype)[MARK] = true;
}

export function uninstallInert() {
	if (typeof HTMLElement === 'undefined') return;
	const proto = /** @type {any} */ (HTMLElement.prototype);
	if (!proto[MARK]) return;
	delete proto.inert;
	delete proto[MARK];
}
`;

/* ------------------------------------------------------------------ svelte/transition, svelte/animate */

const LIBS = ['fade', 'fly', 'scale', 'blur', 'flip', 'flip'];

/** A call of a function of svelte/transition or svelte/animate with host values (MotionLib.lean). */
function genLib(rng) {
	const fn = rng.pick(LIBS);
	const frac = (n) => [n, 100];
	const ts = [0, 25, 50, 100, rng.int(1, 99), rng.int(1, 99)];
	const o = rng.pick([100, 50, 80, 25]);
	const input = { lib: fn, ts: ts.map(frac), o: frac(o) };
	const js = { fn, ts, o: o / 100 };
	if (fn === 'fly') {
		js.x = input.x = rng.int(-200, 200);
		js.y = input.y = rng.int(-200, 200);
		const op = rng.pick([0, 50, 25]);
		input.opacity = frac(op);
		js.opacity = op / 100;
	} else if (fn === 'scale') {
		const st = rng.pick([0, 50, 25, 80]);
		input.start = frac(st);
		js.start = st / 100;
		const op = rng.pick([0, 50]);
		input.opacity = frac(op);
		js.opacity = op / 100;
	} else if (fn === 'blur') {
		js.amount = input.amount = rng.int(1, 20);
		const op = rng.pick([0, 50]);
		input.opacity = frac(op);
		js.opacity = op / 100;
	} else if (fn === 'flip') {
		const r = () => [rng.int(0, 300), rng.int(0, 300), rng.int(10, 200), rng.int(10, 200)];
		js.from = input.from = r();
		js.to = input.to = r();
		js.cw = input.cw = js.to[2];
		js.ch = input.ch = js.to[3];
		js.ox = input.ox = rng.pick([0, js.cw / 2, js.cw]);
		js.oy = input.oy = rng.pick([0, js.ch / 2, js.ch]);
		if (!Number.isInteger(js.ox)) input.ox = [js.cw, 2];
		if (!Number.isInteger(js.oy)) input.oy = [js.ch, 2];
		js.zoom = rng.pick([1, 1, 2]);
		input.zoom = js.zoom;
	}
	return { input, js };
}

function libFiles(sc, out, label) {
	const values = out.values.map((row) => row.map(round4));
	const d2 = out.d2 !== undefined ? round4(out.d2) : null;
	if (values.flat().includes(null) || d2 === null && out.d2 !== undefined) return null;
	const reqs = {
		fade: ['lib.transition.fade.css'],
		fly: ['lib.transition.fly.css'],
		scale: ['lib.transition.scale.css'],
		blur: ['lib.transition.blur.css'],
		flip: ['lib.animate.flip.translate', 'lib.animate.flip.scale', 'lib.animate.flip.duration'].concat(
			sc.js.zoom !== 1 ? ['lib.animate.flip.zoom'] : []
		)
	}[sc.js.fn];
	const test = `// Generated by tools/gen-lean-render-motion-tests.js from the Lean model of svelte/transition
// and svelte/animate (formal/lean/SvelteRender/MotionLib.lean, Annex D.6). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The call: the function, the progress values and the host values it reads. */
const call = ${JSON.stringify(sc.js)};

/** The numbers of the declarations of \`css(t, 1 - t)\` for each progress, rounded to 4 places,
 *  as the model computes them${d2 !== null ? ', and the square of the argument of the duration function' : ''}. */
const expected = ${JSON.stringify(values)};
const d2 = ${JSON.stringify(d2)};

const r = (/** @type {number} */ v) => String(Math.round(v * 10000) / 10000);
const rect = (/** @type {number[]} */ [left, top, width, height]) => ({ left, top, width, height, right: left + width, bottom: top + height, x: left, y: top });

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: 'The css of ${sc.js.fn} gives the numbers of the model at each progress (generated from the Lean model, seed ${label}; client only: the functions read computed styles of DOM elements)',
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		const node = document.createElement('div');
		node.style.opacity = String(call.o);
		document.body.append(node);
		/** @type {any} */
		let config;
		/** @type {number | undefined} */
		let arg;
		if (call.fn === 'flip') {
			node.style.transformOrigin = call.ox + 'px ' + call.oy + 'px';
			Object.defineProperty(node, 'clientWidth', { value: call.cw });
			Object.defineProperty(node, 'clientHeight', { value: call.ch });
			Object.defineProperty(node, 'currentCSSZoom', { value: call.zoom });
			config = module.flip(node, { from: rect(call.from), to: rect(call.to) }, { duration: (/** @type {number} */ d) => ((arg = d), 100) });
		} else if (call.fn === 'fade') config = module.fade(node);
		else if (call.fn === 'fly') config = module.fly(node, { x: call.x, y: call.y, opacity: call.opacity });
		else if (call.fn === 'scale') config = module.scale(node, { start: call.start, opacity: call.opacity });
		else if (call.fn === 'blur') config = module.blur(node, { amount: call.amount, opacity: call.opacity });
		const actual = call.ts.map((/** @type {number} */ k) => {
			const t = k / 100;
			return String(config.css(t, 1 - t)).match(/-?\\d+(\\.\\d+)?(e[-+]?\\d+)?/g)?.map((n) => r(Number(n)));
		});
		assert.deepEqual(actual, expected);
		if (d2 !== null) assert.equal(r(/** @type {number} */ (arg) ** 2), d2);
		node.remove();
	}
});
`;
	return {
		'main.svelte.js': "export * from 'svelte/transition';\nexport { flip } from 'svelte/animate';\n",
		'test.js': test
	};
}

/* ------------------------------------------------------------------ main */

const files = new Map();
const rng = rngOf(seed);
const reasons = {};
for (let i = 0; i < count; i++) {
	const id = String(i).padStart(3, '0');
	for (let attempt = 0; ; attempt++) {
		if (attempt > 500) throw new Error('no scenario for ' + id);
		const sc = genScenario(rng);
		const out = runModel(sc);
		const outH = runModel({ ...sc, intro: false });
		const why = rejected(sc, out) ?? rejected(sc, outH);
		if (why) {
			reasons[why.split(' ')[0]] = (reasons[why.split(' ')[0]] ?? 0) + 1;
			continue;
		}
		files.set(`motion-${id}/main.svelte`, component(sc));
		files.set(`motion-${id}/test.js`, testFile(sc, out, outH, `${seed}/motion/${i}`));
		files.set(`motion-${id}/inert.js`, INERT_JS);
		break;
	}
}
const libCount = Math.ceil(count / 2);
for (let i = 0; i < libCount; i++) {
	const id = String(i).padStart(3, '0');
	for (let attempt = 0; ; attempt++) {
		if (attempt > 500) throw new Error('no call for ' + id);
		const sc = genLib(rng);
		const out = runModel(sc.input);
		if (out.error) throw new Error(out.error);
		const fs_ = libFiles(sc, out, `${seed}/lib/${i}`);
		if (!fs_) continue;
		for (const [f, src] of Object.entries(fs_)) files.set(`lib-${id}/${f}`, src);
		break;
	}
}
if (args.includes('--verbose')) console.error(reasons);

if (check) {
	let bad = 0;
	const want = new Set(files.keys());
	for (const [f, src] of files) {
		const p = path.join(outDir, f);
		if (!fs.existsSync(p) || fs.readFileSync(p, 'utf8') !== src) {
			console.error('differs: ' + f);
			bad++;
		}
	}
	if (fs.existsSync(outDir))
		for (const d of fs.readdirSync(outDir))
			for (const f of fs.readdirSync(path.join(outDir, d)))
				if (!want.has(`${d}/${f}`)) {
					console.error('extra: ' + d + '/' + f);
					bad++;
				}
	if (bad) process.exit(1);
	console.log(`${files.size} files up to date`);
} else {
	fs.rmSync(outDir, { recursive: true, force: true });
	for (const [f, src] of files) {
		const p = path.join(outDir, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, src);
	}
	console.log(`wrote ${files.size} files to ${path.relative(root, outDir)}`);
}
