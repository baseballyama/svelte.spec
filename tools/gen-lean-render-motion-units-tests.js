#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-render-motion-units from the Lean model
// of removable units on the fake clock (formal/lean/SvelteRender/MotionUnits*.lean, Annex D.6,
// spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-units).
//
//   node tools/gen-lean-render-motion-units-tests.js [--seed 1] [--count 40] [--model "<command>"]
//        [--out dir] [--check]
//
// Three families, each a template and a scenario that the model (`svelte-model motion-units`)
// runs; the test replays the scenario in the reference implementation and compares, after each
// step, the elements in the document (by label: "e<id>" and the keys of the enclosing each items,
// key blocks and svelte:element tags), the inert elements, the elements with transition styles
// and the fixed items, and at the end the log of each element (calls of transition functions with
// the function, the parameter and the `direction` of the third argument, calls of deferred configurations with their direction, transition events, `tick`
// calls with their progress rounded to 4 places, calls of animation functions with the tops of
// their rectangles, and the values that teardowns read):
//
// * units-NNN: `#if`, keyed `#each`, `#key` and `<svelte:element>` blocks nested up to two
//   levels, elements with `transition:`, `in:`, `out:` or `in:` and `out:` directives (local or
//   global) whose function references and parameters are state (transition.name.lazy,
//   transition.params.lazy), functions that return deferred configurations, teardowns that read
//   state, and scenarios of flushes that write one or two variables at chosen clock times
//   (outro groups of each items, resumption, key changes, tag changes and toggles).
// * anim-NNN: a keyed each block whose element has an `animate:` directive (and sometimes a
//   transition), reordered, grown and shrunk; the tests install a layout in which the items are
//   rows of height 10 in the order of the in-flow children (position other than absolute).
// * error-NNN: a transition function that throws for an intro or an outro (transition.fn.error):
//   the boundary that encloses the template shows its `failed` snippet.
// * group-NNN: a keyed each block with a `transition:` directive and a teardown: items whose
//   intros have finished and an item whose intro is running are removed in one update that also
//   writes the variable the teardowns read (the reversed item finishes first and waits for its
//   outro group, transition.outro.each-group; the teardowns see the value from before the update,
//   transition.outro.teardown-view), and sometimes one of them is selected again
//   (transition.outro.each-group-resume).
//
// The requirements that a test cites are computed from what the model does in it (its runs and
// their directives and configurations, its log, its observations, the failure of the boundary,
// the items waiting for their outro group, the difference between the client and hydrate modes),
// not from the template alone.
//
// The same scenarios are left out as in tools/gen-lean-render-motion-tests.js (times that are not
// integers, two runs due at the same time in a frame, delayed reversals, rounding), and also
// scenarios that write a variable of a block inside content that is being removed (not updated
// by the model), and removals of animated items that are not fixed.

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
const count = Number(opt('count', '40'));
const model = opt('model', path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' motion-units');
const check = args.includes('--check');
const outDir = opt('out', path.join(root, 'tests/suite/90-formal-render-motion-units'));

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

/** a < b for exact rationals (positive denominators). */
function ratLt(a, b) {
	const [an, ad] = ratOf(a);
	const [bn, bd] = ratOf(b);
	return an * bd < bn * ad;
}

/* ------------------------------------------------------------------ scenarios */

const EASINGS = ['linear', 'linear', 'linear', 'cubicOut', 'quadIn', 'cubicInOut'];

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

function genUnits(rng) {
	const quick = rng.chance(0.4);
	const b = builder(rng, quick);
	const mkEl = (depth) => {
		const n = { el: b.nextEl++, dirs: mkDirs(rng, b, rng.pick(DIR_KINDS)), kids: [] };
		if (rng.chance(0.25)) n.td = b.newVar('num', [rng.int(0, 3)]);
		if (depth < 2 && rng.chance(0.3)) n.kids.push(mkBlock(depth + 1));
		return n;
	};
	const mkBlock = (depth) => {
		const id = b.nextBlk++;
		const kind = rng.pick(['if', 'if', 'each', 'each', 'key', 'dyn']);
		if (kind === 'if') {
			const kids = [mkEl(depth)];
			if (rng.chance(0.3)) kids.push(mkEl(depth));
			return { if: id, var: b.newVar('bool', rng.chance(0.4) ? [1] : []), kids };
		}
		if (kind === 'each') {
			const keys = rng.shuffle([1, 2, 3, 4]).slice(0, rng.int(0, 3));
			return { each: id, var: b.newVar('list', keys), body: [mkEl(depth)] };
		}
		if (kind === 'key') return { key: id, var: b.newVar('num', [rng.int(0, 2)]), kids: [mkEl(depth)] };
		const n = {
			dyn: id,
			var: b.newVar('tag', rng.chance(0.5) ? [rng.int(1, 3)] : []),
			dirs: mkDirs(rng, b, rng.pick(DIR_KINDS)),
			kids: []
		};
		n.el = b.nextEl++;
		if (rng.chance(0.25)) n.td = b.newVar('num', [rng.int(0, 3)]);
		if (depth < 2 && rng.chance(0.3)) n.kids.push(mkEl(depth + 1));
		return n;
	};
	const prog = [mkBlock(0)];
	if (rng.chance(0.4)) prog.push(mkBlock(0));
	if (rng.chance(0.2)) prog.unshift(mkEl(1));
	const steps = [];
	let t = 0;
	const nsteps = rng.int(3, 7);
	const blockVars = b.vars.map((v, i) => [v, i]).filter(([v]) => ['bool', 'list', 'tag'].includes(v.kind));
	const keyVars = [];
	const walk = (ns) => {
		for (const n of ns) {
			if (n.key !== undefined) keyVars.push(n.var);
			walk(n.kids ?? n.body ?? []);
		}
	};
	walk(prog);
	const others = b.vars.map((v, i) => [v, i]).filter(([v, i]) => (v.kind === 'fn' || v.kind === 'num') && !keyVars.includes(i));
	for (let i = 0; i < nsteps; i++) {
		const ws = [];
		const nw = rng.chance(0.25) ? 2 : 1;
		for (let k = 0; k < nw; k++) {
			const pool = rng.chance(0.75) || !others.length ? [...blockVars, ...keyVars.map((v) => [b.vars[v], v])] : others;
			if (!pool.length) continue;
			const [vk, v] = rng.pick(pool);
			if (ws.some(([w]) => w === v)) continue;
			ws.push([v, newValue(rng, vk.kind, b, v)]);
		}
		if (!ws.length) continue;
		steps.push({ set: ws });
		t += quick ? rng.int(5, 90) : rng.int(5, 260);
		steps.push({ until: t });
	}
	steps.push({ until: t + 1000 });
	return { family: 'units', prog, cfgs: b.cfgs, fns: b.fns, env: b.env, vars: b.vars, steps };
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

function genAnim(rng) {
	const b = builder(rng, true);
	const kinds = rng.pick([[], [], ['out'], ['transition']]);
	const el = { el: b.nextEl++, dirs: mkDirs(rng, b, kinds), anim: b.newCfg(), kids: [] };
	b.cfgs[el.anim].delay = rng.pick([0, 0, 20]);
	const keys = rng.shuffle([1, 2, 3, 4, 5]).slice(0, rng.int(2, 5));
	const v = b.newVar('list', keys);
	const prog = [{ each: 0, var: v, body: [el], anim: true }];
	const steps = [];
	let t = 0;
	let cur = keys;
	for (let i = 0; i < rng.int(2, 5); i++) {
		let next = rng.shuffle(cur);
		if (rng.chance(0.3)) next = next.slice(0, Math.max(1, next.length - 1));
		if (rng.chance(0.3)) next = [...next, ...[1, 2, 3, 4, 5].filter((k) => !next.includes(k)).slice(0, 1)];
		cur = next;
		steps.push({ set: [[v, next]] });
		t += rng.int(10, 300);
		steps.push({ until: t });
	}
	steps.push({ until: t + 1000 });
	return { family: 'anim', prog, cfgs: b.cfgs, fns: b.fns, env: b.env, vars: b.vars, steps };
}

function genError(rng) {
	const b = builder(rng, true);
	const good = b.newFn();
	const bad = b.newFn(true);
	const outro = rng.chance(0.5);
	const kind = rng.pick(['transition', 'in', 'out']);
	const usesBad = outro ? kind !== 'in' : kind !== 'out';
	const fnVar = b.newVar('fn', [usesBad ? bad : good]);
	const d = { kind, in: kind !== 'out', out: kind !== 'in', global: rng.chance(0.3), fn: fnVar };
	const other = { el: b.nextEl++, dirs: mkDirs(rng, b, ['transition']), kids: [] };
	const cond = b.newVar('bool', outro ? [1] : []);
	const blockKind = rng.pick(['if', 'each']);
	const target = { el: b.nextEl++, dirs: [d], kids: [] };
	const prog =
		blockKind === 'if'
			? [other, { if: 0, var: cond, kids: [target] }]
			: [other, { each: 0, var: (b.env[cond][1] = outro ? [1, 2] : [], b.vars[cond].kind = 'list', cond), body: [target] }];
	const steps = [{ set: [[cond, blockKind === 'if' ? (outro ? [] : [1]) : outro ? [2] : [1, 2]]] }, { until: 50 }, { set: [[cond, blockKind === 'if' ? (outro ? [1] : []) : [3]]] }, { until: 1000 }];
	return { family: 'error', prog, cfgs: b.cfgs, fns: b.fns, env: b.env, vars: b.vars, steps };
}

function genGroup(rng) {
	const b = builder(rng, true);
	const f = b.newFn();
	b.fns[f].deferred = rng.chance(0.5);
	for (const c of b.fns[f].cfgs) {
		b.cfgs[c].delay = 0;
		b.cfgs[c].duration = rng.pick([100, 150, 200]);
	}
	const fnVar = b.newVar('fn', [f]);
	const d = { kind: 'transition', in: true, out: true, global: rng.chance(0.3), fn: fnVar };
	const td = b.newVar('num', [0]);
	const el = { el: b.nextEl++, dirs: [d], td, kids: [] };
	const keys = rng.shuffle([1, 2, 3, 4]);
	const v = b.newVar('list', keys.slice(0, 2));
	const prog = [{ each: 0, var: v, body: [el] }];
	// the first items finish their intros (or have none), a new item starts its intro, then all
	// of them are removed in one update, which also writes the variable that the teardowns read:
	// the new item reverses and finishes first, and waits for the others of its outro group
	let t = 300;
	const steps = [{ until: t }, { set: [[v, keys.slice(0, 3)]] }];
	t += rng.int(20, 80);
	steps.push({ until: t }, { set: [[v, []], [td, [rng.int(1, 3)]]] });
	if (rng.chance(0.5)) {
		// one item is selected again while the group is being removed
		t += rng.int(10, 60);
		steps.push({ until: t }, { set: [[v, [rng.pick(keys.slice(0, 3))]]] });
	}
	steps.push({ until: t + 1000 });
	return { family: 'group', prog, cfgs: b.cfgs, fns: b.fns, env: b.env, vars: b.vars, steps };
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
	// runs of one element due at the same time in a frame (their order is that of the
	// polyfill's animations); runs of different elements are independent
	const seen = new Map();
	for (const [run, el, time, cpPlays, flush] of out.dues) {
		if (cpPlays && !flush) return 'delayed reversal';
		if (flush) continue;
		const k = el + '@' + String(time);
		if (seen.has(k) && seen.get(k) !== run) return 'two runs of one element due at ' + time;
		seen.set(k, run);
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
	const walk = (ns) => {
		for (const n of ns) {
			if (n.if !== undefined || n.each !== undefined || n.key !== undefined || n.dyn !== undefined) blocks.push(n);
			walk(n.kids ?? n.body ?? []);
		}
	};
	walk(sc.prog);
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
		const added = (i) => (i > 0 ? o.ops[i].present.filter((l) => !o.ops[i - 1].present.includes(l)) : []);
		const logOf = (label) => o.logs.filter(([l]) => l === label).map(([, t, e]) => [String(t), e]);
		const runs = o.runs.map(([label, intro, reverses, anim, cfg, global, isIn, isOut], r) => ({ r, label, intro, reverses, anim, cfg, global, isIn, isOut }));
		const trans = runs.filter((x) => !x.anim);
		if (o.logs.some(([, , e]) => typeof e === 'string')) reqs.add('transition.events');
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
				for (let i = 1; i < o.ops.length; i++) {
					if (left(i).some((l) => ids.includes(idOf(l)))) reqs.add('each.keyed.remove');
					// an item being removed with others is selected again
					const was = o.ops[i - 1].inert.filter((l) => ids.includes(idOf(l)));
					if (o.ops[i].set && was.length > 1 && was.some((l) => o.ops[i].present.includes(l) && !o.ops[i].inert.includes(l)))
						reqs.add('transition.outro.each-group-resume');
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
		units: 'Intros, outros, outro groups, resumptions and teardowns of if, each, key and svelte:element units, with lazy and deferred transition functions, follow the model',
		anim: 'The items of an animated keyed each block that move are animated from their old rows, and removed items are fixed, as the model computes',
		error: 'A transition function that throws for an intro or an outro makes the enclosing boundary show its failed snippet, as the model computes',
		group: 'The items of a keyed each block removed in one update stay until the outros of all of them have finished, an item selected again leaves its group, and teardowns see the values from before the update, as the model computes'
	}[sc.family];
	const allOuts = [outs.client, ...(outs.hydrate ? [outs.hydrate] : [])];
	return `// Generated by tools/gen-lean-render-motion-units-tests.js from the Lean model of removable units
// (formal/lean/SvelteRender/MotionUnits.lean, Annex D.6). Do not edit: regenerate.
import { defineTest } from '#harness';
import { uninstallInert } from './inert.js';

/** Per mode: \`mount\`, the observation after the mount; \`ops\`, the scenario (a flush by button
 *  \`set\`, or an animation frame at clock time \`tick\`) with the observation after each step: the
 *  labels of the elements in the document, of the inert ones, of those with transition styles and
 *  of the fixed items, and whether the boundary failed (sec-annex-d-render-motion-units);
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
	['units', genUnits, count],
	['anim', genAnim, Math.ceil(count / 4)],
	['error', genError, Math.ceil(count / 8)],
	['group', genGroup, Math.ceil(count / 8)]
];
const stats = {};
for (const [fam, gen, n] of families) {
	const rng = rngOf(seed * 1000 + fam.length * 7919 + fam.charCodeAt(0));
	let made = 0;
	let tries = 0;
	while (made < n && tries < n * 60) {
		tries++;
		const sc = gen(rng);
		const outs = { client: runModel(modelInput(sc, true)) };
		const modes = hasDyn(sc.prog) || sc.family !== 'units' ? ['client'] : ['client', 'hydrate'];
		if (modes.includes('hydrate')) outs.hydrate = runModel(modelInput(sc, false));
		const why = rejected(sc, outs.client) ?? (outs.hydrate ? rejected(sc, outs.hydrate) : null);
		if (why) {
			stats[why] = (stats[why] ?? 0) + 1;
			continue;
		}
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
