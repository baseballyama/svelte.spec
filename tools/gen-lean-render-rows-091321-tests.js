#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-render-rows-091321 from the Lean model
// of removable units (formal/lean/SvelteRender/MotionUnits.lean) with animation frames that process
// the due runs at the clock time of the frame (`frameF`, formal/lean/SvelteRender/Rows091321Frame.lean),
// for the theorems of rows 09, 13 and 21 of the coverage table (Rows091321Frame.lean,
// Rows091321Live.lean, Rows091321Timing.lean and Rows091321TimingReach.lean, Annex D.6,
// spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-091321).
//
//   node tools/gen-lean-render-rows-091321-tests.js [--seed 1] [--count 12] [--model "<command>"]
//        [--out dir] [--check]
//
// The model is `svelte-model motion-frames`: each step is a flush or exactly one animation frame
// (`raf.tick(T)` of the harness). The template and the observations are those of
// tools/gen-lean-render-motion-live-tests.js (an `#if` with a nested keyed each block and a `#key`
// block; after each step the elements in the document, the inert ones, those with transition
// styles and the fixed items, and at the end the log of each element). Configurations have
// delays of 0, 20, 30 or 50 ms and various easing functions. The families:
//
// * fixed-NNN (`reach_live_fixed`, transition.outro.wait, sec-pausetransitions): updates separated
//   by zero to three frames, every frame 16 ms after the one before, then frames every 16 ms for
//   640 ms; easings include `backOut`, which overshoots (the theorem does not need `EasOK`).
// * two-NNN (`reach_live_two`, sec-runtransition step 6.a.iii, sec-startrun steps 7 to 10,
//   sec-finishrun): updates with no frame between them, then one frame 1000 ms later, which starts
//   the runs whose delay has ended at its own time (at least one run starts there), then a second
//   frame at that time plus the longest duration, which finishes them.
// * reverse-NNN (`reach_reverse`, `reach_counterpart`, `reach_progress`, sec-transition-reversal,
//   transition.reverse.intro-to-outro, transition.reverse.outro-to-intro, transition.run.tick):
//   the `#if` is toggled several times while its transitions run, with frames every 20 ms, so each
//   run reverses the one before it from its progress at the frame where it starts; the log holds
//   the values given to `tick`.
//
// After the last step the generator checks on the model output that no element is inert, no item
// waits and the elements in the document are exactly those of the content that the final values
// of the variables select (the conclusion of `reach_live_fixed` and `reach_live_two`), and, for the
// configurations whose easing maps [0, 1] into [0, 1], that every value given to `tick` is in
// [0, 1] (`reach_progress`); it fails otherwise. The requirements that a test cites are computed
// from what the model does in it, as in tools/gen-lean-render-motion-int-tests.js.

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const args = process.argv.slice(2);
const opt = (name, dflt) => {
	const i = args.indexOf('--' + name);
	return i >= 0 ? args[i + 1] : dflt;
};
const seed = Number(opt('seed', '1'));
const count = Number(opt('count', '12'));
const model = opt('model', path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' motion-frames');
const check = args.includes('--check');
const outDir = opt('out', path.join(root, 'tests/suite/90-formal-render-rows-091321'));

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
		chance: (p) => next() < p,
		shuffle: (xs) => {
			const a = [...xs];
			for (let i = a.length - 1; i > 0; i--) {
				const j = Math.floor(next() * (i + 1));
				[a[i], a[j]] = [a[j], a[i]];
			}
			return a;
		}
	};
}

function runModel(input) {
	const out = execSync(model, { input: JSON.stringify(input), encoding: 'utf8', shell: '/bin/sh', cwd: root });
	return JSON.parse(out);
}

/* ------------------------------------------------------------------ numbers */

function ratOf(s) {
	const [n, d] = String(s).split('/');
	return [BigInt(n), BigInt(d ?? '1')];
}

/** Math.round(q * 10000) / 10000 as a String, or null when floating point could round either way. */
function round4(s) {
	const [n, d] = ratOf(s);
	const x = n * 10000n;
	const num = 2n * x + d;
	const den = 2n * d;
	let r = num / den;
	if (num % den !== 0n && num < 0n !== den < 0n) r -= 1n;
	const frac = num - r * den;
	const margin = frac < den - frac ? frac : den - frac;
	if (margin * 1000000n < den) return null;
	if (r === 0n) return '0';
	const neg = r < 0n;
	const a = neg ? -r : r;
	const ip = a / 10000n;
	const fp = String(a % 10000n).padStart(4, '0').replace(/0+$/, '');
	return (neg ? '-' : '') + String(ip) + (fp ? '.' + fp : '');
}

const isInt = (s) => !String(s).includes('/');

/** a + b for exact rationals, as a string. */
function ratAdd(a, b) {
	const [an, ad] = ratOf(a);
	const [bn, bd] = ratOf(b);
	let n = an * bd + bn * ad;
	let d = ad * bd;
	const g = (x, y) => (y === 0n ? x : g(y, x % y));
	const k = g(n < 0n ? -n : n, d);
	n /= k;
	d /= k;
	return d === 1n ? String(n) : `${n}/${d}`;
}

/** a < b for exact rationals (positive denominators). */
function ratLt(a, b) {
	const [an, ad] = ratOf(a);
	const [bn, bd] = ratOf(b);
	return an * bd < bn * ad;
}

/* ------------------------------------------------------------------ scenarios */

const EASINGS = ['linear', 'linear', 'linear', 'cubicOut', 'quadIn', 'cubicInOut'];
/** Easings that map [0, 1] into [0, 1] (`EasOK`), and one that overshoots. */
const EAS_OK = ['linear', 'linear', 'cubicOut', 'quadIn', 'cubicInOut'];
const EAS_ANY = [...EAS_OK, 'backOut'];
const DELAYS = [0, 0, 20, 30, 50];

/** A fresh scenario builder: variables with their kinds, configurations and functions. */
function builder(rng, quick) {
	const b = { vars: [], cfgs: [], fns: [], nextEl: 1, nextBlk: 0, env: [] };
	b.newVar = (kind, init) => {
		const v = b.vars.length;
		b.vars.push({ kind });
		b.env.push([v, init]);
		return v;
	};
	b.newCfg = () => {
		b.cfgs.push({
			delay: rng.pick([0, 0, 0, 0, 20, 30, 50]),
			duration: rng.pick([0, 60, 80, 100, 100, 120, 150, 200]),
			easing: quick ? 'linear' : rng.pick(EASINGS),
			css: rng.chance(0.85),
			tick: rng.chance(0.85)
		});
		return b.cfgs.length - 1;
	};
	b.newFn = (throws = false) => {
		const n = rng.chance(0.3) ? 2 : 1;
		const cfgs = [];
		for (let i = 0; i < n; i++) cfgs.push(b.newCfg());
		b.fns.push({ throws, deferred: rng.chance(0.25), cfgs });
		return b.fns.length - 1;
	};
	return b;
}

const DIR_KINDS = [['transition'], ['transition'], ['in'], ['out'], ['in', 'out'], []];

function mkDirs(rng, b, kinds) {
	return kinds.map((k) => {
		const f = b.fns.length && rng.chance(0.4) ? rng.int(0, b.fns.length - 1) : b.newFn();
		const fnVar = b.newVar('fn', [f]);
		const par = b.fns[f].cfgs.length > 1 || rng.chance(0.2) ? b.newVar('num', [rng.int(0, 1)]) : undefined;
		const d = { kind: k, in: k !== 'out', out: k !== 'in', global: rng.chance(0.3), fn: fnVar };
		if (par !== undefined) d.par = par;
		return d;
	});
}

function newValue(rng, kind, b, v) {
	const cur = b.env.find(([w]) => w === v)?.[1] ?? [];
	switch (kind) {
		case 'bool':
			return cur.length ? [] : [1];
		case 'list': {
			const keys = rng.shuffle([1, 2, 3, 4]);
			return keys.slice(0, rng.int(0, 4));
		}
		case 'tag':
			return rng.chance(0.4) ? [] : [rng.int(1, 3)];
		case 'fn':
			return [rng.int(0, b.fns.length - 1)];
		default:
			return [rng.int(0, 3)];
	}
}

/** A transition function with one configuration with the given delay, duration and easing. */
function fnWith(b, delay, duration, easing) {
	const f = b.newFn();
	b.fns[f].cfgs = b.fns[f].cfgs.slice(0, 1);
	const c = b.cfgs[b.fns[f].cfgs[0]];
	c.delay = delay;
	c.duration = duration;
	c.easing = easing;
	return f;
}

/** An element with one transition directive of the given kinds, each with its own function of
 *  one configuration (`eas`: the easings to pick from). */
function elWith(rng, b, kinds, durs, eas) {
	const n = { el: b.nextEl++, dirs: [], kids: [] };
	for (const k of kinds) {
		const fnVar = b.newVar('fn', [fnWith(b, rng.pick(DELAYS), rng.pick(durs), rng.pick(eas))]);
		n.dirs.push({ kind: k, in: k !== 'out', out: k !== 'in', global: rng.chance(0.3), fn: fnVar });
	}
	return n;
}

/** One animation frame every `dt` ms after `t`, up to and including `end`. */
function framesBy(steps, t, end, dt) {
	for (let u = t + dt; u < end; u += dt) steps.push({ frame: u });
	steps.push({ frame: end });
	return end;
}

function shownLabels(sc, env) {
	const acc = [];
	const val = (v) => env.get(v) ?? [];
	const walk = (ns, label) => {
		for (const n of ns) {
			if (n.if !== undefined) {
				if (val(n.var).length) walk(n.kids, label);
			} else if (n.each !== undefined) {
				for (const k of val(n.var)) walk(n.body, label + '-' + k);
			} else if (n.key !== undefined) walk(n.kids, label + '-' + (val(n.var)[0] ?? 0));
			else if (n.el !== undefined && n.dyn === undefined) {
				acc.push(`e${n.el}${label}`);
				walk(n.kids, label);
			} else throw new Error('shownLabels: unsupported node ' + JSON.stringify(n));
		}
	};
	walk(sc.prog, '');
	return acc.sort();
}


/** Updates as in the live family of tools/gen-lean-render-motion-live-tests.js; `gap` adds the frames between two updates. */
function genUpdates(rng, gap, eas) {
	const b = builder(rng, true);
	const outer = elWith(rng, b, rng.pick([['out'], ['transition'], ['in'], []]), [60, 120, 180], eas);
	const item = elWith(rng, b, [rng.pick(['transition', 'out', 'in'])], [80, 140, 220], eas);
	if (rng.chance(0.3)) item.kids.push(elWith(rng, b, ['out'], [60, 160], eas));
	const keys = rng.shuffle([1, 2, 3, 4]);
	const lv = b.newVar('list', keys.slice(0, rng.int(1, 3)));
	outer.kids.push({ each: 1, var: lv, body: [item] });
	const cv = b.newVar('bool', [1]);
	const prog = [{ if: 0, var: cv, kids: [outer] }];
	let kv = null;
	if (rng.chance(0.6)) {
		kv = b.newVar('num', [0]);
		prog.push({ key: 2, var: kv, kids: [elWith(rng, b, [rng.pick(['transition', 'out'])], [60, 100, 160], eas)] });
	}
	let t = 304;
	const steps = [{ frame: t }];
	const n = rng.int(3, 6);
	let on = true;
	for (let i = 0; i < n; i++) {
		const r = rng.int(0, 9);
		if (r < 3 || (!on && r < 6)) {
			on = !on;
			steps.push({ set: [[cv, on ? [1] : []]] });
		} else if (kv !== null && r < 5) steps.push({ set: [[kv, [rng.int(0, 3)]]] });
		else if (on) steps.push({ set: [[lv, rng.shuffle(keys).slice(0, rng.int(0, 4))]] });
		else continue;
		t = gap(steps, t);
	}
	return { b, prog, steps, t };
}

/** `reach_live_fixed`: every frame is 16 ms after the one before. */
function genFixed(rng) {
	const { b, prog, steps, t: t0 } = genUpdates(rng, (steps, t) => {
		const k = rng.int(0, 3);
		return k > 0 ? framesBy(steps, t, t + 16 * k, 16) : t;
	}, EAS_ANY);
	framesBy(steps, t0, t0 + 640, 16);
	return { family: 'fixed', prog, cfgs: b.cfgs, fns: b.fns, env: b.env, vars: b.vars, steps };
}

/** `reach_live_two`: no frame between the updates, then two frames, the second one the longest
 *  duration after the first. */
function genTwo(rng) {
	const { b, prog, steps, t } = genUpdates(rng, (steps, t) => t, EAS_OK);
	const d = Math.max(0, ...b.cfgs.map((c) => c.duration));
	steps.push({ frame: t + 1000 });
	steps.push({ frame: t + 1000 + d });
	return { family: 'two', prog, cfgs: b.cfgs, fns: b.fns, env: b.env, vars: b.vars, steps, first: t + 1000 };
}

/** `reach_reverse`, `reach_counterpart`, `reach_progress`: an `#if` toggled while its transitions
 *  run. */
function genReverse(rng) {
	const b = builder(rng, true);
	const kinds = rng.pick([['transition'], ['transition'], ['in', 'out']]);
	const el = elWith(rng, b, kinds, [100, 160, 200], EAS_OK);
	for (const f of b.fns) for (const c of f.cfgs) b.cfgs[c].tick = true;
	if (rng.chance(0.4)) el.kids.push(elWith(rng, b, ['transition'], [80, 120], EAS_OK));
	const cv = b.newVar('bool', [1]);
	const prog = [{ if: 0, var: cv, kids: [el] }];
	let t = 300;
	const steps = [{ frame: t }];
	let on = true;
	const n = rng.int(2, 5);
	for (let i = 0; i < n; i++) {
		on = !on;
		steps.push({ set: [[cv, on ? [1] : []]] });
		t = framesBy(steps, t, t + 20 * rng.int(1, 4), 20);
	}
	t = framesBy(steps, t, t + 320, 20);
	steps.push({ frame: t + 1000 });
	steps.push({ frame: t + 2000 });
	return { family: 'reverse', prog, cfgs: b.cfgs, fns: b.fns, env: b.env, vars: b.vars, steps };
}

/* ------------------------------------------------------------------ checks */

function blockOfVar(sc) {
	const m = new Map();
	const walk = (ns, depth) => {
		for (const n of ns) {
			if (n.if !== undefined || n.each !== undefined || n.key !== undefined || n.dyn !== undefined) m.set(n.var, depth);
			walk(n.kids ?? n.body ?? [], n.el !== undefined && n.dyn === undefined ? depth : depth + 1);
		}
	};
	walk(sc.prog, 0);
	return m;
}

function rejected(sc, out) {
	if (out.error) return 'error ' + out.error;
	for (const op of out.ops) if (op.tick !== undefined && !isInt(op.tick)) return 'non-integer time';
	// two runs of one element processed by the same frame: the model takes them in order of due
	// time (the order of the finish events of Web Animations), the harness in the order in which
	// their animations were created; runs of different elements are independent
	const seen = new Map();
	for (const [run, el, time, , flush] of out.dues) {
		if (flush) continue;
		const k = el + '@' + String(time);
		if (seen.has(k) && seen.get(k) !== run) return 'two runs of one element in one frame';
		seen.set(k, run);
	}
	// the harness (tests/harness/dom.js) differs from Web Animations in two ways that the model does
	// not follow, so the scenarios that depend on them are left out:
	// - it rounds the duration of an animation to an integer, so a run whose duration is not an
	//   integer ends at a different frame when a frame lies between the two end times;
	// - it runs the `finish` handler of a delay animation while it updates the animations in order of
	//   creation, so the current time of an animation created after it still has the value of the
	//   previous frame. Web Animations updates every animation before it dispatches finish events.
	//   A run that ends its delay at a frame reads the progress of a counterpart whose animation was
	//   created at or after the request of the run (sec-startrun step 5).
	const frameTimes = out.ops.filter((op) => op.tick !== undefined).map((op) => String(op.tick));
	const runs = out.runs.map(([, , , , , , , , cp, req, start, dur, at]) => ({ cp, req, start, dur, at }));
	for (const x of runs) {
		if (x.dur === null || isInt(x.dur)) continue;
		const [n, d] = ratOf(x.dur);
		const rounded = String((2n * n + d) / (2n * d));
		const end = ratAdd(x.start, x.dur);
		const endR = ratAdd(x.start, rounded);
		const [lo, hi] = ratLt(end, endR) ? [end, endR] : [endR, end];
		if (frameTimes.some((f) => !ratLt(f, lo) && ratLt(f, hi))) return 'harness rounds a duration';
	}
	for (const x of runs) {
		if (x.cp === null || x.at === null || x.at === x.req || out.ops[x.at].tick === undefined) continue;
		const c = runs[x.cp];
		if (c && c.at !== null && c.at >= x.req && c.at <= x.at) return 'harness reads a stale current time';
	}
	// `two`: the first frame starts a run that the second one finishes
	if (sc.family === 'two') {
		const first = String(sc.first);
		const started = out.dues.some(([, , time, , flush]) => !flush && String(time) === first) &&
			out.logs.some(([, t, e]) => String(t) === first && (e === 'introstart' || e === 'outrostart'));
		if (!started) return 'no run started by the first frame';
	}
	for (const [, , e] of out.logs) if (Array.isArray(e) && e[0] === 'tick' && round4(e[1]) === null) return 'rounding';
	if (out.unfixed.length) return 'unfixed animated item';
	// a write of the variable of a block nested in content that is being removed
	const depth = blockOfVar(sc);
	let prev = null;
	for (const op of out.ops) {
		if (op.set && prev) {
			for (const [v] of op.set) if ((depth.get(v) ?? 0) > 0 && prev.frozen.includes(v)) return 'update inside a unit being removed';
		}
		prev = op;
	}
	if (!out.logs.some(([, , e]) => typeof e === 'string' || (Array.isArray(e) && e[0] === 'anim'))) return 'nothing happens';
	return null;
}

/* ------------------------------------------------------------------ requirements */

/** The template nodes by element id, with the blocks that enclose them. */
function elementsOf(sc) {
	const m = new Map();
	const walk = (ns, ctx) => {
		for (const n of ns) {
			if (n.el !== undefined) m.set(n.el, { n, ctx });
			walk(n.kids ?? n.body ?? [], [...ctx, n]);
		}
	};
	walk(sc.prog, []);
	return m;
}

const idOf = (label) => Number(label.slice(1).split('-')[0]);
const lastKey = (label) => label.split('-').slice(1).at(-1);
const prefixOf = (label) => label.split('-').slice(0, -1).join('-');
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

/** The requirements that a test exercises, from what the model computes for it (its runs, log,
 *  observations and the failure of the boundary), not from the template alone. */
function requirements(sc, outs, exps) {
	const reqs = new Set();
	const els = elementsOf(sc);
	const init = new Map(sc.env.map(([v, val]) => [v, val]));
	const dirsOf = (label) => els.get(idOf(label))?.n.dirs ?? [];
	const directIds = (ns) => ns.filter((n) => n.el !== undefined).map((n) => n.el);
	const blocks = [];
	// the number of label segments ("-<key>") that name a unit of each block: one per enclosing
	// each item, key block and `<svelte:element>`, and its own for an each or key block
	const segs = new Map();
	const isBlock = (n) => n.if !== undefined || n.each !== undefined || n.key !== undefined || n.dyn !== undefined;
	const walk = (ns, ctx) => {
		for (const n of ns) {
			if (isBlock(n)) {
				blocks.push(n);
				const outer = ctx.filter((c) => c.each !== undefined || c.key !== undefined || c.dyn !== undefined).length;
				segs.set(n, outer + (n.each !== undefined || n.key !== undefined ? 1 : 0));
			}
			walk(n.kids ?? n.body ?? [], [...ctx, n]);
		}
	};
	walk(sc.prog, []);
	const inside = (b, l) => (els.get(idOf(l))?.ctx ?? []).includes(b);
	const unitOf = (b, l) => l.split('-').slice(1, segs.get(b) + 1).join('-');
	for (const o of outs) {
		// the variables after each step and the clock time of each step
		const envs = [];
		const times = [];
		let env = new Map(init);
		let now = '0';
		for (const op of o.ops) {
			if (op.set) {
				env = new Map(env);
				for (const [v, val] of op.set) env.set(v, val);
			}
			if (op.tick !== undefined) now = String(op.tick);
			envs.push(env);
			times.push(now);
		}
		const left = (i) => (i > 0 ? o.ops[i - 1].present.filter((l) => !o.ops[i].present.includes(l)) : []);
		const once = (xs, l) => xs.filter((x) => x === l).length === 1;
		// elements of a unit selected again by flush `i` while it was being removed
		// (transition.outro.resume): inert before, kept and no longer inert after
		const resumedAt = (i) =>
			i > 0 && o.ops[i].set
				? o.ops[i - 1].inert.filter((l) => once(o.ops[i - 1].present, l) && once(o.ops[i].present, l) && !o.ops[i].inert.includes(l))
				: [];
		// the first step of the run of steps up to `i` at which `l` is inert
		const inertSince = (l, i) => {
			let s = i;
			while (s > 0 && o.ops[s - 1].inert.includes(l)) s--;
			return s;
		};
		for (let i = 1; i < o.ops.length; i++) if (resumedAt(i).length) reqs.add('transition.outro.resume');
		const added = (i) => (i > 0 ? o.ops[i].present.filter((l) => !o.ops[i - 1].present.includes(l)) : []);
		const logOf = (label) => o.logs.filter(([l]) => l === label).map(([, t, e]) => [String(t), e]);
		const runs = o.runs.map(([label, intro, reverses, anim, cfg, global, isIn, isOut], r) => ({ r, label, intro, reverses, anim, cfg, global, isIn, isOut }));
		const trans = runs.filter((x) => !x.anim);
		if (o.logs.some(([, , e]) => typeof e === 'string')) reqs.add('transition.events');
		// values given to `tick` other than at the start of a run (those are not compared)
		const startSet = new Set(o.starts.map(([el, t]) => `${el}@${t}`));
		const ticks = o.logs.filter(([l, t, e]) => Array.isArray(e) && e[0] === 'tick' && !startSet.has(`${l}@${t}`));
		if (ticks.length) reqs.add('transition.run.tick');
		const runCfg = new Map();
		for (const [label, , , anim, cfg] of o.runs) if (!anim) runCfg.set(label, [...(runCfg.get(label) ?? []), cfg]);
		if (ticks.some(([l]) => (runCfg.get(l) ?? []).some((c) => (sc.cfgs[c]?.easing ?? 'linear') !== 'linear')))
			reqs.add('transition.run.easing');
		for (const [label, t, e] of o.logs)
			if (e === 'outrostart' && logOf(label).some(([t2, e2]) => e2 === 'outroend' && ratLt(t, t2)))
				reqs.add('transition.outro.wait');
		for (const x of trans) {
			reqs.add(`transition.${x.intro ? 'intro' : 'outro'}.${x.global ? 'global' : 'local'}`);
			if (x.isIn !== x.isOut) reqs.add('transition.direction');
			if (x.reverses) reqs.add('transition.direction').add(x.intro ? 'transition.reverse.outro-to-intro' : 'transition.reverse.intro-to-outro');
			if ((sc.cfgs[x.cfg]?.delay ?? 0) > 0 && o.dues.some(([r]) => r === x.r)) reqs.add('transition.run.delay');
		}
		for (let i = 1; i < o.ops.length; i++) {
			for (const l of left(i)) {
				const ds = dirsOf(l);
				if (ds.length && ds.every((d) => d.kind === 'in')) reqs.add('transition.outro.in-only');
			}
		}
		for (const [label, , e] of o.logs) {
			if (!Array.isArray(e)) continue;
			if (e[0] === 'deferred') reqs.add('transition.fn.deferred');
			if (e[0] === 'call') {
				// the test logs the element, the parameter and the direction of each call
				reqs.add('transition.fn.arguments');
				const ds = dirsOf(label);
				if (!ds.some((d) => same(init.get(d.fn), [e[1]]))) reqs.add('transition.name.lazy');
				if (e[2] !== null && ds.some((d) => d.par !== undefined) && !ds.some((d) => d.par !== undefined && (init.get(d.par) ?? [0])[0] === e[2]))
					reqs.add('transition.params.lazy');
			}
		}
		const labels = [...new Set(o.logs.map(([l]) => l))];
		for (const l of labels) {
			const es = logOf(l).map(([, e]) => e);
			const n = (k) => es.filter((e) => Array.isArray(e) && e[0] === k).length;
			if (n('deferred') > n('call') && n('deferred') > 1) reqs.add('transition.fn.deferred-each-run');
		}
		// a teardown, after the outros of its content, that sees the value from before the flush
		// that started the removal, different from the current one
		for (const [label, t, e] of o.logs) {
			if (!Array.isArray(e) || e[0] !== 'teardown') continue;
			const td = els.get(idOf(label))?.n.td;
			if (td === undefined) continue;
			for (let i = 1; i < o.ops.length; i++)
				if (o.ops[i].tick !== undefined && times[i] === String(t) && left(i).includes(label) && !same(e[1], envs[i].get(td) ?? []))
					reqs.add('transition.outro.teardown-view');
		}
		if (o.ops.some((op) => op.waiting && op.waiting.length)) reqs.add('transition.outro.each-group');
		if (o.ops.some((op) => op.inert && op.inert.length)) reqs.add('transition.outro.inert');
		if (o.ops.some((op) => op.failed)) reqs.add('transition.fn.error');
		if (o.ops.some((op) => op.fixed && op.fixed.length)) reqs.add('animate.fix');
		for (const b of blocks) {
			if (b.each !== undefined) {
				const ids = directIds(b.body);
				const keysAt = (i) => envs[i].get(b.var) ?? [];
				for (let i = 1; i < o.ops.length; i++) {
					if (left(i).some((l) => ids.includes(idOf(l)))) reqs.add('each.keyed.remove');
					// an item being removed is selected again by the each block: its key is written
					// back by this flush and its element, inert before, stays and is no longer inert
					if (!o.ops[i].set || !o.ops[i].set.some(([v]) => v === b.var)) continue;
					for (const l of resumedAt(i).filter((l) => ids.includes(idOf(l)))) {
						const k = Number(lastKey(l));
						if (keysAt(i - 1).includes(k) || !keysAt(i).includes(k)) continue;
						reqs.add('each.keyed.resume-outro').add('transition.outro.resume');
						// the outro group: the last flush that removed the key, with the other shown
						// items it removed; the items of the group not selected again since then
						let j = i - 1;
						while (j > 0 && !(keysAt(j - 1).includes(k) && !keysAt(j).includes(k))) j--;
						if (j === 0) continue;
						const shownBefore = (m) => o.ops[j - 1].present.includes(m) && !o.ops[j - 1].inert.includes(m);
						const group = o.ops[j - 1].present.filter((m) => ids.includes(idOf(m)) && shownBefore(m) && keysAt(j - 1).includes(Number(lastKey(m))) && !keysAt(j).includes(Number(lastKey(m))));
						if (group.length < 2 || !group.includes(l)) continue;
						const mates = group.filter((m) => m !== l && envs.slice(j, i + 1).every((e) => !(e.get(b.var) ?? []).includes(Number(lastKey(m)))));
						// another item of the group, still in the document before this flush, leaves
						// (in this flush or later) while the selected item is shown: it did not wait
						// for the selected item
						for (let s = i; s < o.ops.length; s++) {
							if (!o.ops[s].present.includes(l) || o.ops[s].inert.includes(l)) break;
							if (mates.some((m) => o.ops[i - 1].present.includes(m) && left(s).includes(m))) {
								reqs.add('transition.outro.each-group-resume');
								break;
							}
						}
					}
				}
				if (b.anim) {
					const animLabels = new Set(o.logs.filter(([, , e]) => Array.isArray(e) && e[0] === 'anim').map(([l, t]) => l + '@' + t));
					if (animLabels.size) reqs.add('animate.run');
					if (runs.some((x) => x.anim)) reqs.add('animate.play').add('animate.no-events');
					for (let i = 1; i < o.ops.length; i++) {
						if (!o.ops[i].set) continue;
						const kept = o.ops[i].present.filter((l) => ids.includes(idOf(l)) && o.ops[i - 1].present.includes(l));
						if (left(i).length || added(i).length || kept.some((l) => !animLabels.has(l + '@' + times[i]))) reqs.add('animate.run.unchanged');
					}
				}
			}
			if (b.if !== undefined || b.key !== undefined) {
				// the content of an `#if` or `#key` block selected again by a write of its variable
				// while it is being removed: elements of that content, inert before, are kept and
				// no longer inert
				for (let i = 1; i < o.ops.length; i++) {
					if (!o.ops[i].set || !o.ops[i].set.some(([v]) => v === b.var)) continue;
					const before = envs[i - 1].get(b.var) ?? [];
					const after = envs[i].get(b.var) ?? [];
					const sel =
						b.if !== undefined
							? before.length === 0 && after.length
							: !same(before, after);
					if (!sel) continue;
					const own = (l) => inside(b, l) && (b.if !== undefined || l.split('-')[segs.get(b)] === String(after[0] ?? 0));
					for (const l of resumedAt(i).filter(own)) {
						reqs.add(b.if !== undefined ? 'if.update.resume-outro' : 'key.resume-outro');
						// content of the same unit whose own removal started before that of the
						// unit stays inert (transition.outro.resume-removed)
						for (const m of o.ops[i - 1].inert)
							if (m !== l && own(m) && unitOf(b, m) === unitOf(b, l) && o.ops[i].inert.includes(m) && once(o.ops[i].present, m) && inertSince(m, i - 1) < inertSince(l, i - 1))
								reqs.add('transition.outro.resume-removed');
					}
				}
			}
			if (b.key !== undefined) {
				const ids = directIds(b.kids);
				for (const op of o.ops) {
					const ls = op.present.filter((l) => ids.includes(idOf(l)));
					if (ls.some((a) => ls.some((c) => a !== c && idOf(a) === idOf(c) && prefixOf(a) === prefixOf(c)))) reqs.add('key.transition');
				}
			}
			if (b.dyn !== undefined) {
				const own = (l) => idOf(l) === b.el;
				for (let i = 1; i < o.ops.length; i++) {
					const before = envs[i - 1].get(b.var) ?? [];
					const after = envs[i].get(b.var) ?? [];
					if (o.ops[i].tick !== undefined && left(i).some(own) && after.length === 0) reqs.add('transition.svelte-element.toggle');
					if (!o.ops[i].set || !o.ops[i].set.some(([v]) => v === b.var)) continue;
					const shown = added(i).filter(own);
					if (before.length === 0 && after.length && shown.length) {
						if (trans.some((x) => x.intro && shown.includes(x.label))) reqs.add('transition.svelte-element.toggle');
						const inside = [b.el, ...directIds(b.kids)];
						const sfx = shown.map(lastKey);
						if (trans.some((x) => x.intro && !x.global && inside.includes(idOf(x.label)) && sfx.includes(lastKey(x.label)) && added(i).includes(x.label)))
							reqs.add('transition.intro.local.transparent');
					}
					if (before.length && after.length && before[0] !== after[0] && left(i).some(own) && shown.length) reqs.add('transition.svelte-element.replace');
				}
			}
		}
	}
	if (exps.hydrate && !same(exps.client, exps.hydrate)) reqs.add('transition.intro.hydrate-option');
	return [...reqs].sort();
}

/* ------------------------------------------------------------------ files */

const TAGS = ['div', 'section', 'article'];

function jsVal(kind, v) {
	switch (kind) {
		case 'bool':
			return v.length ? 'true' : 'false';
		case 'list':
			return JSON.stringify(v);
		case 'tag':
			return v.length ? String(v[0]) : 'null';
		case 'fn':
			return `t${v[0] ?? 0}`;
		default:
			return String(v[0] ?? 0);
	}
}

function component(sc) {
	const L = [];
	L.push('<script>');
	L.push("\timport { installInert } from './inert.js';");
	const easings = [...new Set(sc.cfgs.map((c) => c.easing))].sort();
	L.push(`\timport { ${easings.join(', ')} } from 'svelte/easing';`);
	L.push('');
	L.push('\tinstallInert();');
	L.push('');
	L.push(`\tconst T = ${JSON.stringify(TAGS)};`);
	L.push('\t/** @param {string} id @param {string} what */');
	L.push('\tconst log = (id, what) => console.log(`${id}@${performance.now()}:${what}`);');
	L.push('\t/** @param {number} t */');
	L.push('\tconst r = (t) => Math.round(t * 10000) / 10000;');
	sc.cfgs.forEach((c, i) => {
		const props = [`delay: ${c.delay}`, `duration: ${c.duration}`, `easing: ${c.easing}`];
		if (c.css) props.push('css: (t) => `opacity: ${t}`');
		if (c.tick) props.push("tick: (t) => log(node.id, 'tick ' + r(t))");
		L.push('');
		L.push('\t/** @param {Element} node */');
		L.push(`\tconst c${i} = (node) => ({ ${props.join(', ')} });`);
	});
	sc.fns.forEach((f, i) => {
		L.push('');
		L.push('\t/** @param {Element} node @param {any} p @param {{ direction: string }} o */');
		L.push(`\tfunction t${i}(node, p, o) {`);
		L.push(`\t\tlog(node.id, 'call ${i} ' + (typeof p === 'number' ? p : JSON.stringify(p)) + ' ' + o.direction);`);
		if (f.throws) L.push(`\t\tthrow new Error('t${i}');`);
		else {
			L.push(`\t\tconst c = [${f.cfgs.map((c) => 'c' + c).join(', ')}][typeof p === 'number' ? p : 0] ?? c${f.cfgs[0]};`);
			if (f.deferred) L.push("\t\treturn (/** @type {any} */ o) => (log(node.id, 'deferred ' + o.direction), c(node));");
			else L.push('\t\treturn c(node);');
		}
		L.push('\t}');
	});
	const anims = [];
	const walkA = (ns) => {
		for (const n of ns) {
			if (n.anim !== undefined && n.el !== undefined) anims.push(n.anim);
			walkA(n.kids ?? n.body ?? []);
		}
	};
	walkA(sc.prog);
	for (const a of anims) {
		L.push('');
		L.push('\t/** @param {Element} node @param {{ from: DOMRect, to: DOMRect }} rects */');
		L.push(`\tfunction a${a}(node, { from, to }) {`);
		L.push(`\t\tlog(node.id, 'anim ' + from.top + ' ' + to.top);`);
		L.push(`\t\treturn c${a}(node);`);
		L.push('\t}');
	}
	L.push('');
	sc.vars.forEach((v, i) => {
		const init = sc.env.find(([w]) => w === i)?.[1] ?? [];
		L.push(`\tlet v${i} = $state(${jsVal(v.kind, init)});`);
	});
	L.push('</script>');
	L.push('');
	const sets = sc.steps.filter((s) => s.set);
	sets.forEach((s, i) => {
		const body = s.set.map(([v, val]) => `v${v} = ${jsVal(sc.vars[v].kind, val)}`).join('; ');
		L.push(`<button onclick={() => { ${body}; }}>s${i}</button>`);
	});
	L.push('');
	L.push('<output>');
	L.push('\t<svelte:boundary>');
	const evs = ['introstart', 'introend', 'outrostart', 'outroend'].map((e) => `on${e}={(e) => log(e.currentTarget.id, '${e}')}`);
	const attrs = (n, idExpr) => {
		const ds = (n.dirs ?? []).map((d) => `${d.kind}:v${d.fn}${d.global ? '|global' : ''}${d.par !== undefined ? `={v${d.par}}` : ''}`);
		const a = [`id="${idExpr}"`, ...ds, ...((n.dirs ?? []).length ? evs : [])];
		if (n.anim !== undefined) a.push(`animate:a${n.anim}`);
		if (n.td !== undefined) a.push(`{@attach (node) => () => log(node.id, 'teardown ' + v${n.td})}`);
		return a.join(' ');
	};
	const emit = (ns, ind, label) => {
		for (const n of ns) {
			if (n.if !== undefined) {
				L.push(`${ind}{#if v${n.var}}`);
				emit(n.kids, ind + '\t', label);
				L.push(`${ind}{/if}`);
			} else if (n.each !== undefined) {
				const open = n.anim ? `${ind}<div class="list">` : null;
				if (open) L.push(open);
				const ii = n.anim ? ind + '\t' : ind;
				L.push(`${ii}{#each v${n.var} as k${n.each} (k${n.each})}`);
				emit(n.body, ii + '\t', label + `-{k${n.each}}`);
				L.push(`${ii}{/each}`);
				if (open) L.push(`${ind}</div>`);
			} else if (n.key !== undefined) {
				L.push(`${ind}{#key v${n.var}}`);
				emit(n.kids, ind + '\t', label + `-{v${n.var}}`);
				L.push(`${ind}{/key}`);
			} else if (n.dyn !== undefined) {
				const lab = label + `-{v${n.var}}`;
				L.push(`${ind}<svelte:element this={v${n.var} === null ? null : T[v${n.var} - 1]} ${attrs(n, `e${n.el}${lab}`)}>`);
				emit(n.kids, ind + '\t', lab);
				L.push(`${ind}</svelte:element>`);
			} else {
				const a = attrs(n, `e${n.el}${label}`);
				if (n.kids.length === 0) L.push(`${ind}<p ${a}>${n.el}</p>`);
				else {
					L.push(`${ind}<div ${a}>`);
					emit(n.kids, ind + '\t', label);
					L.push(`${ind}</div>`);
				}
			}
		}
	};
	emit(sc.prog, '\t\t', '');
	L.push('\t\t{#snippet failed()}<p id="failed">failed</p>{/snippet}');
	L.push('\t</svelte:boundary>');
	L.push('</output>');
	return L.join('\n') + '\n';
}

function modelInput(sc, intro) {
	const strip = (ns) =>
		ns.map((n) => {
			const o = { ...n };
			if (o.dyn !== undefined) delete o.el;
			if (o.anim === true) delete o.anim;
			if (o.kids) o.kids = strip(o.kids);
			if (o.body) o.body = strip(o.body);
			if (o.dirs) o.dirs = o.dirs.map(({ kind, ...d }) => d);
			return o;
		});
	const prog = strip(sc.prog).map(function fix(n) {
		if (n.dyn !== undefined) {
			const src = findDyn(sc.prog, n.dyn);
			n.dyn = src.el;
		}
		(n.kids ?? n.body ?? []).forEach(fix);
		return n;
	});
	return { prog, cfgs: sc.cfgs, fns: sc.fns, env: sc.env, intro, steps: sc.steps };
}

function findDyn(ns, id) {
	for (const n of ns) {
		if (n.dyn === id) return n;
		const r = findDyn(n.kids ?? n.body ?? [], id);
		if (r) return r;
	}
	return null;
}

function hasDyn(ns) {
	return ns.some((n) => n.dyn !== undefined || hasDyn(n.kids ?? n.body ?? []));
}

function expectedLog(out) {
	const starts = new Set(out.starts.map(([el, t]) => `${el}@${t}`));
	const reuses = new Set(out.reuses.map(([el, t]) => `${el}@${t}`));
	const res = {};
	for (const [el, t, e] of out.logs) {
		let entry;
		if (Array.isArray(e)) {
			if (e[0] === 'tick') {
				if (starts.has(`${el}@${t}`)) continue;
				entry = 'tick ' + round4(e[1]);
			} else if (e[0] === 'call') {
				if (reuses.has(`${el}@${t}`)) continue;
				// without a parameters expression the second argument is an empty object
				// (transition.fn.params-default)
				entry = 'call ' + e[1] + ' ' + (e[2] === null ? '{}' : e[2]) + ' ' + e[3];
			} else if (e[0] === 'deferred') entry = 'deferred ' + e[1];
			else if (e[0] === 'anim') entry = 'anim ' + e[1] + ' ' + e[2];
			else if (e[0] === 'teardown') entry = 'teardown ' + (e[1][0] ?? 0);
		} else entry = e;
		res[el] ??= [];
		const last = res[el].at(-1);
		if (last && last[0] === Number(t)) last[1].push(entry);
		else res[el].push([Number(t), [entry]]);
	}
	for (const k in res) for (const g of res[k]) g[1].sort();
	return res;
}

/** Elements with separate `in:` and `out:` directives that both have `css` (see the generator of
 *  tools/gen-lean-render-motion-tests.js): their transition styles are not compared. */
function ambiguousIds(sc) {
	const acc = [];
	const walk = (ns) => {
		for (const n of ns) {
			if (n.el !== undefined && (n.dirs ?? []).filter((d) => d.kind !== 'transition').length > 1) acc.push(n.el);
			if (n.el !== undefined && n.anim !== undefined && (n.dirs ?? []).length) acc.push(n.el);
			walk(n.kids ?? n.body ?? []);
		}
	};
	walk(sc.prog);
	return acc;
}

function expectations(sc, out) {
	const sets = [];
	let si = 0;
	for (const s of sc.steps) if (s.set) sets.push(si++);
	let k = 0;
	const ops = out.ops.slice(1).map((op) => {
		const o = { present: op.present, inert: op.inert, styled: op.styled, fixed: op.fixed, failed: op.failed };
		if (op.set) return { set: sets[k++], ...o };
		return { tick: Number(op.tick), ...o };
	});
	const m = out.ops[0];
	const starts = [...new Set(out.starts.map(([el, t]) => `${el}@${t}`))].sort();
	const reuses = [...new Set(out.reuses.map(([el, t]) => `${el}@${t}`))].sort();
	return { mount: { present: m.present, inert: m.inert, styled: m.styled, fixed: m.fixed, failed: m.failed }, ops, expected: expectedLog(out), starts, reuses };
}

function testFile(sc, outs, modes, label) {
	const amb = ambiguousIds(sc);
	const exps = { client: expectations(sc, outs.client), hydrate: outs.hydrate ? expectations(sc, outs.hydrate) : null };
	const client = JSON.stringify(exps.client);
	const hydrate = outs.hydrate ? JSON.stringify(exps.hydrate) : null;
	const desc = {
		fixed: 'After any sequence of updates, animation frames every 16 ms finish or abort every outro, so no element stays inert and the document holds only shown content, as the model computes',
		two: 'After any sequence of updates, a late animation frame starts the delayed runs at its own time and a second frame one duration later finishes them, so no element stays inert and the document holds only shown content, as the model computes',
		reverse: 'An #if block toggled while its transitions run reverses each run from the progress of the run it replaces at the frame where it starts, and every value given to tick is between 0 and 1, as the model computes'
	}[sc.family];
	const allOuts = [outs.client, ...(outs.hydrate ? [outs.hydrate] : [])];
	return `// Generated by tools/gen-lean-render-rows-091321-tests.js from the Lean model of removable units
// with frames at their clock times (formal/lean/SvelteRender/MotionUnits.lean and Rows091321Frame.lean;
// theorems in Rows091321Live.lean, Rows091321Timing.lean and Rows091321TimingReach.lean, Annex D.6).
// Do not edit: regenerate.
import { defineTest } from '#harness';
import { uninstallInert } from './inert.js';

/** Per mode: \`mount\`, the observation after the mount; \`ops\`, the scenario (a flush by button
 *  \`set\`, or an animation frame at clock time \`tick\`) with the observation after each step: the
 *  labels of the elements in the document, of the inert ones, of those with transition styles and
 *  of the fixed items, and whether the boundary failed (sec-annex-d-render-motion-units, sec-annex-d-render-rows-091321);
 *  \`expected\`, the log of each element: [clock time, sorted entries]; \`starts\`, the clock times
 *  at which runs start (their \`tick\` calls are not compared); \`reuses\`, requests of \`out:\` outros
 *  that follow an aborted outro of the same element (whether they call the transition function is
 *  implementation-defined, Annex E). */
const client = ${client};
const hydrate = ${hydrate === null || hydrate === client ? 'client' : hydrate};

/** Elements whose transition styles are not compared (see the generator). */
const unstyled = ${JSON.stringify(amb.map((e) => 'e' + e))};

export default defineTest({
	spec: ${JSON.stringify(requirements(sc, allOuts, exps))},
	description: '${desc} (generated from the Lean model, seed ${label})',
	kind: 'runtime',
	modes: ${JSON.stringify(modes)},

	test({ target, assert, flushSync, raf, logs, mode, window }) {
		const { mount, ops, expected } = mode === 'hydrate' ? hydrate : client;
		const starts = new Set((mode === 'hydrate' ? hydrate : client).starts);
		const reuses = new Set((mode === 'hydrate' ? hydrate : client).reuses);
		const original = window.Element.prototype.getBoundingClientRect;
		// the layout of the items of animated each blocks: rows of height 10 in the order of the
		// children of the list that are in the flow
		window.Element.prototype.getBoundingClientRect = function () {
			const parent = this.parentElement;
			const flow = parent ? [...parent.children].filter((c) => /** @type {HTMLElement} */ (c).style.position !== 'absolute') : [];
			const top = Math.max(0, flow.indexOf(this)) * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};
		try {
			const buttons = target.querySelectorAll('button');
			const [output] = target.querySelectorAll('output');
			const labels = (/** @type {(e: HTMLElement) => boolean} */ f) =>
				[...output.querySelectorAll('[id^="e"]')]
					.filter((e) => !unstyled.includes(e.id.split('-')[0]) || f === all)
					.filter((e) => f(/** @type {HTMLElement} */ (e)))
					.map((e) => e.id)
					.sort();
			const all = () => true;
			const observe = (/** @type {any} */ o, /** @type {string} */ at) => {
				assert.deepEqual(labels(all), o.present, at + ': elements in the document');
				assert.deepEqual(labels((e) => e.inert === true), o.inert.filter((/** @type {string} */ l) => !unstyled.includes(l.split('-')[0])), at + ': inert elements');
				assert.deepEqual(labels((e) => e.style.opacity !== ''), o.styled.filter((/** @type {string} */ l) => !unstyled.includes(l.split('-')[0])), at + ': elements with transition styles');
				assert.deepEqual(labels((e) => e.style.position === 'absolute'), o.fixed.filter((/** @type {string} */ l) => !unstyled.includes(l.split('-')[0])), at + ': fixed items');
				assert.equal(output.querySelector('#failed') !== null, o.failed, at + ': failed boundary');
			};
			observe(mount, 'mount');
			for (let i = 0; i < ops.length; i++) {
				const op = ops[i];
				if (op.set !== undefined) {
					buttons[op.set].click();
					flushSync();
				} else raf.tick(op.tick);
				observe(op, 'step ' + i + ' (' + JSON.stringify(op.set !== undefined ? { set: op.set } : { tick: op.tick }) + ')');
			}
			/** @type {Record<string, [number, string[]][]>} */
			const actual = {};
			for (const line of logs) {
				const m = /^(e[\\d-]+)@([\\d.]+):(.*)$/.exec(String(line));
				if (!m) continue;
				const [, el, time, entry] = m;
				if (entry.startsWith('tick ') && starts.has(el + '@' + time)) continue;
				if (entry.startsWith('call ') && reuses.has(el + '@' + time)) continue;
				actual[el] ??= [];
				const last = actual[el].at(-1);
				if (last && last[0] === Number(time)) last[1].push(entry);
				else actual[el].push([Number(time), [entry]]);
			}
			for (const k in actual) for (const g of actual[k]) g[1].sort();
			for (const k of [...new Set([...Object.keys(actual), ...Object.keys(expected)])].sort())
				assert.deepEqual(actual[k], expected[k], 'log of ' + k + ': ' + JSON.stringify(actual[k]));
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
			uninstallInert();
		}
	}
});
`;
}

/* ------------------------------------------------------------------ main */

const files = new Map();
const inert = fs.readFileSync(path.join(root, 'tests/suite/90-formal-render-motion/motion-000/inert.js'), 'utf8');
const families = [
	['fixed', genFixed, count],
	['two', genTwo, count],
	['reverse', genReverse, count]
];
const stats = {};
for (const [fam, gen, n, salt] of families) {
	const rng = rngOf(seed * 1000 + fam.length * 7919 + fam.charCodeAt(0) + (salt ?? 0) * 104729);
	let made = 0;
	let tries = 0;
	while (made < n && tries < n * 60) {
		tries++;
		const sc = gen(rng);
		if (!sc) {
			stats['no item waiting for a running one'] = (stats['no item waiting for a running one'] ?? 0) + 1;
			continue;
		}
		const outs = { client: runModel(modelInput(sc, true)) };
		const modes = hasDyn(sc.prog) || sc.family !== 'units' ? ['client'] : ['client', 'hydrate'];
		if (modes.includes('hydrate')) outs.hydrate = runModel(modelInput(sc, false));
		const why = rejected(sc, outs.client) ?? (outs.hydrate ? rejected(sc, outs.hydrate) : null);
		if (why) {
			stats[why] = (stats[why] ?? 0) + 1;
			continue;
		}
		// the conclusion of `reach_live_fixed` and `reach_live_two`: at the last frame nothing is
		// inert, no item waits, and the document holds exactly the content that the variables select
		// (no unit is being removed)
		const finalEnv = new Map(sc.env.map(([v, val]) => [v, val]));
		for (const st of sc.steps) if (st.set) for (const [v, val] of st.set) finalEnv.set(v, val);
		const shown = shownLabels(sc, finalEnv);
		for (const o of Object.values(outs)) {
			const last = o.ops.at(-1);
			if (last.inert.length || last.waiting.length || (!last.failed && !same([...last.present].sort(), shown)))
				throw new Error(`model contradicts reach_live_fixed / reach_live_two in ${fam}: ${JSON.stringify(last)}, expected ${JSON.stringify(shown)}`);
		}
		// the conclusion of `reach_progress`: every value given to `tick` by a run whose easing maps
		// [0, 1] into [0, 1] is in [0, 1]
		const overshoot = new Set();
		for (const o of Object.values(outs))
			for (const [label, , , anim, cfg] of o.runs) if (!anim && !EAS_OK.includes(sc.cfgs[cfg]?.easing ?? 'linear')) overshoot.add(label);
		for (const o of Object.values(outs))
			for (const [label, , e] of o.logs)
				if (Array.isArray(e) && e[0] === 'tick' && !overshoot.has(label) && (ratLt(e[1], '0') || ratLt('1', e[1])))
					throw new Error(`model contradicts reach_progress in ${fam}: tick ${e[1]}`);
		const name = `${fam}-${String(made).padStart(3, '0')}`;
		files.set(`${name}/main.svelte`, component(sc));
		files.set(`${name}/test.js`, testFile(sc, outs, modes, `${seed}/${fam}/${made}`));
		files.set(`${name}/inert.js`, inert);
		made++;
	}
	if (made < n) console.error(`${fam}: only ${made} of ${n} scenarios after ${tries} tries`);
}

if (check) {
	let bad = 0;
	for (const [rel, text] of files) {
		const p = path.join(outDir, rel);
		if (!fs.existsSync(p) || fs.readFileSync(p, 'utf8') !== text) {
			console.error(`out of date: ${rel}`);
			bad++;
		}
	}
	if (fs.existsSync(outDir)) {
		for (const d of fs.readdirSync(outDir)) {
			for (const f of fs.readdirSync(path.join(outDir, d))) if (!files.has(`${d}/${f}`)) {
				console.error(`extra: ${d}/${f}`);
				bad++;
			}
		}
	}
	process.exit(bad ? 1 : 0);
}
fs.rmSync(outDir, { recursive: true, force: true });
for (const [rel, text] of files) {
	const p = path.join(outDir, rel);
	fs.mkdirSync(path.dirname(p), { recursive: true });
	fs.writeFileSync(p, text);
}
console.log(`wrote ${files.size / 3} tests to ${path.relative(root, outDir)}; rejected: ${JSON.stringify(stats)}`);
