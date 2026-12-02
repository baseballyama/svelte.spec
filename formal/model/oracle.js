// An invariant oracle for the generated programs of the differential tester (Annex D.2). It checks properties that do
// not come from the algorithms of the specification or of the reference, but from what the documentation promises to
// users (INV-A ... INV-O below). It only observes the calls a program makes (state, get, set, derived, effect, pre,
// root, untrack, flushSync) and keeps its own record of the values: a shadow copy of every source, and the functions of
// the deriveds, which it evaluates by itself without side effects. So the same oracle checks the model
// (reactivity.js) and any runtime that offers these operations, such as the reference (oracle-process.js).
//
// What a check calls "the truth" of a signal is: for a source, the last value written to it; for a derived, its
// function applied to the truths of what it reads.
//
// Checks (ids of the invariants of the specification review). Keys are `INV:sub-kind`; the sub-kind names the case.
//   INV-A   at every checkpoint (an outermost flushSync() that returns, the flush that flushSync(fn) performs before
//           fn, and a settled tick), every live effect has run, and every signal its last run read (tracked) still
//           has the value it read. Sub-kinds: never-ran, stale, and -after-error when an exception escaped before.
//           Reads of sources and deriveds created by the same run are not dependencies outside async mode
//           (sec-reactivity-owned-sources); a stale read of such a derived is counted as CARVE-OUT:owned-derived.
//   INV-BC  every read outside a teardown returns the truth (reads in reactions and outside them). A derived whose
//           owner effect is gone is skipped (derived_inert). A derived whose last evaluation read signals untracked
//           has no known truth while only those changed (it may keep its value or be evaluated again).
//   INV-C2  a derived is not evaluated again while none of the signals its last evaluation read (tracked) changed
//           since that evaluation started.
//   INV-D   an effect does not run again while none of the signals its last run read changed since that run started
//           (a derived changes when it is evaluated to another value).
//   INV-B2  an effect does not run while one of its ancestor effects (not running) is stale; the sub-kind names the
//           kinds of both (`user>pre`: a pre effect in a user effect) and who wrote what the ancestor read (outside:
//           a step of the program; self; child: a descendant; other). `checked-after-changed-dep`: a derived was
//           evaluated without being read, although every reaction that read it read a changed signal before it.
//   INV-E   no effect runs twice in one flush in which no reaction wrote; a flush ends normally or with
//           effect_update_depth_exceeded (counted as INFO:depth-exceeded); cut-off: the trace limit was reached.
//   INV-F   no effect runs and no derived is evaluated inside a write.
//   INV-G   after a flushSync() called by an effect returns, every effect that is not running is up to date; the
//           sub-kind says whether such an effect ran later in the enclosing flush, was destroyed, or had not run by
//           the next checkpoint.
//   INV-L   a teardown runs at most once, before the next run of its effect and after the teardowns of the effects its
//           run created; a dead effect never runs again; every teardown has run when the program ends.
//   INV-L2  a teardown run by a flush sees the values from before the batch, plus its own writes (only checked while
//           no reaction has written a changed value, and no teardown has written, since the last checkpoint, so that
//           the batch is the writes since the last checkpoint); a teardown run by destroying a root outside a flush
//           sees the truth.
//   INV-O   a user effect does not run inside the call that creates it; a pre effect does; a user effect does not run
//           while a pre effect is stale because of writes from outside the flush.
//   INV-H   untrack(fn) calls fn once and returns its result.
//   INV-X   an effect is not run while it is running (re-entered through flushSync()).

import { errorText } from './trace.js';

const SKIP = Symbol('skip');

/**
 * @param {object} R0 the operations of the runtime: state, get, set, derived, effect, pre, root, untrack, flushSync
 * @returns {{ R: object, log: (x: any) => void, violations: object[], finish: () => void, escaped: () => void }}
 */
export function createOracle(R0, rawLog) {
	let clock = 0;
	/** @type {any[]} */
	const frames = [];
	const violations = [];
	const meta = new Map();
	const nodes = [];
	let pure = 0;
	let pureView = null;
	let pureMemo = null;
	let errorEscaped = false;
	let reactionWrites = false;
	let flushWrites = false;
	let afterNested = [];
	let snapshot = new Map();
	let runsInFlush = new Map();
	let step = 0;
	let effectCount = 0;
	/** while not null, the sources that truth evaluations read */
	let collect = null;

	const violate = (inv, sub, detail) => {
		violations.push({ inv, sub, key: `${inv}:${sub}`, step, detail });
	};

	const nameOf = (s) => meta.get(s)?.name ?? '?';
	const nodeName = (n) => n?.name ?? `#${n?.id}`;

	// --- truth

	const viewCurrent = (s) => meta.get(s).value;

	function truthIn(view, s) {
		const info = meta.get(s);
		if (info === undefined) throw SKIP;
		if (info.type === 'source') {
			if (collect !== null) collect.add(s);
			return view(s);
		}
		if (pureMemo.has(s)) return pureMemo.get(s);
		// A derived that read signals untracked in its last evaluation keeps the values those reads returned until a
		// tracked read changes. If only untracked reads changed, both the cached value and a new evaluation (after a
		// tracked input was written and written back, INV-D is version-based) are correct: the truth is unknown.
		const last = info.last;
		if (last !== null && last.reads.some((r) => r.untracked)) {
			if (view !== viewCurrent) throw SKIP;
			const untrackedChanged = last.reads.some((r) => r.untracked && truthIn(view, r.s) !== r.v);
			const trackedChanged = last.reads.some((r) => !r.untracked && truthIn(view, r.s) !== r.v);
			if (untrackedChanged && !trackedChanged) throw SKIP;
		}
		const saved = pureView;
		pureView = view;
		pure++;
		try {
			const v = info.f();
			pureMemo.set(s, v);
			return v;
		} finally {
			pure--;
			pureView = saved;
		}
	}

	/** The truth of s in view, or SKIP */
	function truth(s, view = viewCurrent) {
		const outer = pureMemo;
		pureMemo = new Map();
		try {
			return truthIn(view, s);
		} catch (e) {
			if (e === SKIP) return SKIP;
			throw e;
		} finally {
			pureMemo = outer;
		}
	}

	// --- frames

	const top = () => frames[frames.length - 1];
	const inside = (kind) => frames.some((f) => f.kind === kind);
	/** the teardown frame that is above the innermost effect run, if any */
	function teardownFrame() {
		for (let i = frames.length - 1; i >= 0; i--) {
			if (frames[i].kind === 'teardown') return frames[i];
			if (frames[i].kind === 'run') return null;
		}
		return null;
	}
	/** the innermost run of an effect or root in progress */
	function ownerRun() {
		for (let i = frames.length - 1; i >= 0; i--) if (frames[i].kind === 'run' || frames[i].kind === 'root') return frames[i].run;
		return null;
	}
	/** the innermost effect run or teardown, which a write is attributed to */
	function innermostWriter() {
		for (let i = frames.length - 1; i >= 0; i--) {
			if (frames[i].kind === 'run') return { kind: 'run', node: frames[i].node };
			if (frames[i].kind === 'teardown') return { kind: 'teardown', node: frames[i].node };
		}
		return null;
	}

	/** The sources behind a signal: itself, or those its derived function reads (as the truth evaluates it) */
	function sourcesBehind(sig) {
		const saved = collect;
		collect = new Set();
		try {
			truth(sig);
			return [...collect];
		} finally {
			collect = saved;
		}
	}

	/**
	 * Who made a run stale: for each stale read, the writers of the changes of the sources behind it since the run
	 * started. 'outside' (a step of the program), 'self', 'child' (a descendant of node), or 'other'.
	 */
	function staleCause(run, node) {
		const kinds = new Set();
		for (const r of run.reads) {
			if (r.owned || r.ownedDerived) continue;
			const t = truth(r.s);
			if (t === SKIP || t === r.v) continue;
			for (const src of sourcesBehind(r.s)) {
				for (const w of meta.get(src).writers) {
					if (w.clock <= run.start) continue;
					if (w.node === null) kinds.add('outside');
					else if (w.node === node) kinds.add(w.kind === 'teardown' ? 'self-teardown' : 'self');
					else if (isDescendant(w.node, node)) kinds.add('child');
					else kinds.add('other');
				}
			}
		}
		return [...kinds].sort().join('+') || 'unknown';
	}

	function isDescendant(n, ancestor) {
		for (let a = n.parent; a !== null; a = a.parent) if (a === ancestor) return true;
		return false;
	}

	/** Whether a check may evaluate derived d: some reaction read it, and every signal it read before d is unchanged */
	function reachable(d) {
		const records = [];
		for (const [, info] of meta) if (info.type === 'derived' && info.last !== null) records.push(info.last.reads.filter((r) => !r.untracked));
		for (const node of nodes) {
			if (!node.alive || node.kind === 'root') continue;
			const last = node.runs[node.runs.length - 1];
			if (last !== undefined) records.push(last.reads);
		}
		let readers = 0;
		for (const reads of records) {
			const i = reads.findIndex((r) => r.s === d);
			if (i === -1) continue;
			readers++;
			if (reads.slice(0, i).every((r) => r.s === d || r.owned || r.ownedDerived || truth(r.s) === r.v || truth(r.s) === SKIP)) return true;
		}
		return readers === 0;
	}

	/** the innermost frame of an effect run or derived evaluation */
	function innermostReaction() {
		for (let i = frames.length - 1; i >= 0; i--) if (frames[i].kind === 'run' || frames[i].kind === 'eval') return frames[i];
		return null;
	}
	const inReaction = () => frames.some((f) => f.kind === 'run' || f.kind === 'teardown' || f.kind === 'eval');
	/** runs that count for INV-E: in a flushSync, or in a microtask flush (no call of the program in progress) */
	const inFlush = () => frames.length === 0 || inside('flush');

	const ownerDead = (run) => run !== null && (run.superseded || !run.node.alive);

	function changedSince(s, clockValue) {
		const info = meta.get(s);
		return info !== undefined && info.changes.some((c) => c > clockValue);
	}

	function kill(node) {
		if (!node.alive) return;
		node.alive = false;
		for (const run of node.runs) for (const child of run.children) kill(child);
	}

	function* descendants(run) {
		for (const child of run.children) {
			yield child;
			for (const r of child.runs) yield* descendants(r);
		}
	}

	/**
	 * The tracked reads of a run whose signal now has another truth. Reads of sources created by the run, and (unless
	 * ownedDeriveds) of deriveds created by the run, are left out: outside async mode they are not dependencies
	 * (sec-reactivity-owned-sources; sveltejs/svelte#15564, #16823).
	 */
	function staleReads(run, ownedDeriveds = false) {
		const out = [];
		for (const r of run.reads) {
			if (r.owned || (r.ownedDerived && !ownedDeriveds)) continue;
			const t = truth(r.s);
			if (t !== SKIP && t !== r.v) out.push(`${nameOf(r.s)} read ${r.v}, now ${t}`);
		}
		return out;
	}

	// --- operations

	const R = {
		state(v, name) {
			if (pure) throw new Error('state in a derived');
			const s = R0.state(v);
			const run = ownerRun();
			meta.set(s, { type: 'source', name: name ?? `src${meta.size}`, value: v, changes: [], writers: [], ownerRun: run });
			if (run !== null) run.owned.add(s);
			return s;
		},

		derived(f, name) {
			const info = { type: 'derived', name: name ?? `der${meta.size}`, f, value: undefined, changes: [], last: null, owner: ownerRun() };
			const wrapped = () => {
				if (inside('set')) violate('INV-F', 'derived-in-write', `${info.name} evaluated inside a write`);
				const td = teardownFrame() !== null;
				// INV-B2: an evaluation that no read asks for directly is part of a check of a reaction that read the
				// derived. It must be one in which every dependency read before it is unchanged (the check stops at
				// the first dependency that changed).
				const f0 = top();
				if (!td && !(f0?.kind === 'get' && f0.s === d) && !reachable(d)) {
					violate('INV-B2', 'checked-after-changed-dep', `${info.name} evaluated, but every reaction that read it read a changed signal before it`);
				}
				if (!td && info.last !== null && !inside('set')) {
					const legit = info.last.reads.some((r) => {
						if (r.untracked) return false;
						if (changedSince(r.s, info.last.start)) return true;
						const t = truth(r.s);
						return t !== SKIP && t !== r.v;
					});
					if (!legit) violate('INV-C2', 'unchanged-inputs', `${info.name} evaluated again with unchanged inputs`);
				}
				const rec = { start: ++clock, reads: [] };
				frames.push({ kind: 'eval', rec });
				let v;
				try {
					v = info.f();
				} finally {
					frames.pop();
				}
				if (!td) {
					if (info.last !== null && v !== info.value) info.changes.push(++clock);
					info.value = v;
					info.last = rec;
				}
				return v;
			};
			const d = R0.derived(wrapped);
			meta.set(d, info);
			const run = info.owner;
			if (run !== null) run.ownedDeriveds.add(d);
			return d;
		},

		get(s) {
			if (pure) return truthIn(pureView, s);
			frames.push({ kind: 'get', s });
			let v;
			try {
				v = R0.get(s);
			} finally {
				frames.pop();
			}
			clock++;
			const t = top();
			const info = meta.get(s);
			if (t?.kind === 'run' && t.node !== null) t.run.reads.push({ s, v, owned: t.run.owned.has(s), ownedDerived: t.run.ownedDeriveds.has(s) });
			else {
				// (reads of a derived's function, tracked or not, for the truth of a derived with untracked reads)
				const ev = innermostReaction();
				if (ev?.kind === 'eval') ev.rec.reads.push({ s, v, untracked: t !== ev });
			}
			if (info === undefined) return v;
			const td = teardownFrame();
			if (td !== null) checkTeardownRead(td, s, v);
			else if (!(info.type === 'derived' && ownerDead(info.owner))) {
				const expected = truth(s);
				if (expected !== SKIP && expected !== v) {
					const where = t === undefined ? 'outside' : t.kind === 'run' ? 'effect' : t.kind === 'eval' ? 'derived' : t.kind;
					violate('INV-BC', where, `${nameOf(s)} read ${v}, truth ${expected}${t?.kind === 'run' ? ` in ${nodeName(t.node)}` : ''}`);
				}
			}
			return v;
		},

		set(s, v) {
			if (pure) throw new Error('write in a derived');
			const info = meta.get(s);
			const old = info.value;
			frames.push({ kind: 'set' });
			try {
				R0.set(s, v);
			} finally {
				frames.pop();
			}
			clock++;
			if (old !== v) {
				info.value = v;
				info.changes.push(clock);
				const w = innermostWriter();
				info.writers.push({ clock, node: w?.node ?? null, kind: w?.kind ?? 'outside' });
				if (inReaction()) reactionWrites = flushWrites = true;
			}
			const td = teardownFrame();
			if (td !== null) {
				td.writes.set(s, v);
				// (a teardown sees its own view: a write equal to the current value may still change what later
				// teardowns of the flush see, so INV-L2 is no longer checked until the next checkpoint)
				reactionWrites = true;
			}
			if (inReaction()) flushWrites = true;
			const run = ownerRun();
			if (run !== null && run.node !== null) run.writes.add(s);
		},

		untrack(f) {
			if (pure) return f();
			let calls = 0;
			let result;
			frames.push({ kind: 'untrack' });
			try {
				const out = R0.untrack(() => {
					calls++;
					return (result = f());
				});
				if (calls !== 1 || out !== result) violate('INV-H', 'untrack-call', `untrack called fn ${calls} times`);
				return out;
			} finally {
				frames.pop();
			}
		},

		effect: (f) => createEffect('user', f),
		pre: (f) => createEffect('pre', f),

		root(f) {
			const node = { id: nodes.length, kind: 'root', name: `r${nodes.filter((n) => n.kind === 'root').length}`, parent: null, alive: true, runs: [], stack: [] };
			nodes.push(node);
			const run = { node, start: ++clock, reads: [], owned: new Set(), ownedDeriveds: new Set(), children: [], writes: new Set(), superseded: false };
			node.runs.push(run);
			const stop = R0.root(() => {
				frames.push({ kind: 'root', run, node: null });
				try {
					return f();
				} finally {
					frames.pop();
				}
			});
			return () => {
				frames.push({ kind: 'destroy' });
				try {
					stop();
				} finally {
					frames.pop();
				}
				kill(node);
				for (const n of descendants(run)) {
					const last = n.runs[n.runs.length - 1];
					if (last?.teardown && !last.teardown.called) violate('INV-L', 'teardown-not-run-on-destroy', `${nodeName(n)}`);
				}
			};
		},

		flushSync(f) {
			const outer = frames.length === 0;
			// (a flushSync() in a reaction that no flush runs, such as a pre effect run by its creation, is a flush
			// of its own for INV-E)
			const outermost = !inside('flush');
			frames.push({ kind: 'flush' });
			let ok = false;
			try {
				// (flushSync(fn) first flushes what is pending, then calls fn and flushes again: two flushes for INV-E)
				const result =
					f === undefined
						? R0.flushSync()
						: R0.flushSync(() => {
								if (outer) checkpoint('flushSync before fn');
								return f();
							});
				ok = true;
				return result;
			} catch (e) {
				if (!errorEscaped || outer) onError(e);
				errorEscaped = true;
				throw e;
			} finally {
				frames.pop();
				if (outer && ok) checkpoint('flushSync');
				if (!outer && ok && !errorEscaped) nestedCheck(ownerRun()?.node?.kind ?? 'other');
				if (!outer && outermost) endFlush();
			}
		},

		async tick() {
			await new Promise((resolve) => setTimeout(resolve, 0));
			if (frames.length === 0) checkpoint('tick');
		},

		step() {
			step++;
		}
	};

	function createEffect(kind, f) {
		const parentRun = ownerRun();
		const node = {
			id: nodes.length,
			kind,
			name: null,
			parent: parentRun?.node ?? null,
			alive: true,
			runs: [],
			stack: [],
			creating: true
		};
		nodes.push(node);
		if (parentRun !== null) parentRun.children.push(node);
		// (an effect created by a run of an effect that was destroyed during that run is never reachable)
		if (parentRun !== null && parentRun.node !== null && (!parentRun.node.alive || parentRun.superseded)) node.alive = false;
		const wrapped = () => {
			if (inside('set')) violate('INV-F', 'effect-in-write', `${nodeName(node)} ran inside a write`);
			if (node.runs.length === 0) {
				if (kind === 'user' && node.creating) violate('INV-O', 'user-sync', `${nodeName(node)} ran in its creation`);
			}
			if (!node.alive) violate('INV-L', 'dead-ran', `${nodeName(node)} ran after it was destroyed`);
			const previous = node.runs[node.runs.length - 1];
			if (node.stack.length > 0) violate('INV-X', 'reentered', `${nodeName(node)} re-entered`);
			if (previous !== undefined && node.stack.length === 0) {
				// INV-D
				const legit = previous.reads.some((r) => {
					if (r.owned) return false;
					if (changedSince(r.s, previous.start)) return true;
					const t = truth(r.s);
					return t !== SKIP && t !== r.v;
				});
				if (!legit) violate('INV-D', 'unchanged-inputs', `${nodeName(node)} ran again with unchanged inputs`);
				// INV-L
				for (const n of descendants(previous)) {
					const last = n.runs[n.runs.length - 1];
					if (last?.teardown && !last.teardown.called) violate('INV-L', 'child-teardown-not-run', `${nodeName(n)} before ${nodeName(node)} reran`);
				}
				if (previous.teardown && !previous.teardown.called) violate('INV-L', 'teardown-not-run', `${nodeName(node)}`);
				for (const child of previous.children) kill(child);
				previous.superseded = true;
			}
			// INV-B2
			for (let a = node.parent; a !== null && a.kind !== 'root'; a = a.parent) {
				if (a.stack.length > 0 || !a.alive) continue;
				const last = a.runs[a.runs.length - 1];
				if (last === undefined) continue;
				const stale = staleReads(last);
				if (stale.length > 0) {
					violate('INV-B2', `${a.kind}>${node.kind}:parent-stale-by-${staleCause(last, a)}`, `${nodeName(node)} ran while ${nodeName(a)} is stale (${stale.join(', ')})`);
				}
			}
			if (inFlush()) runsInFlush.set(node, (runsInFlush.get(node) ?? 0) + 1);
			// INV-O: a user effect runs only once no pre effect is left that writes from outside the flush made stale
			if (kind === 'user' && inFlush() && !errorEscaped) {
				for (const p of nodes) {
					if (p.kind !== 'pre' || !p.alive || p.stack.length > 0 || p === node) continue;
					const last = p.runs[p.runs.length - 1];
					if (last === undefined || staleReads(last).length === 0) continue;
					if (staleCause(last, p) === 'outside') violate('INV-O', 'user-before-stale-pre', `${nodeName(node)} ran before ${nodeName(p)}`);
				}
			}
			const run = { node, start: ++clock, reads: [], owned: new Set(), ownedDeriveds: new Set(), children: [], writes: new Set(), superseded: false, teardown: null };
			node.runs.push(run);
			node.stack.push(run);
			frames.push({ kind: 'run', run, node });
			let result;
			try {
				result = f();
			} finally {
				frames.pop();
				node.stack.pop();
				run.end = ++clock;
				// (a run that finished last is the one an INV-A check looks at)
				node.runs.splice(node.runs.indexOf(run), 1);
				node.runs.push(run);
			}
			if (typeof result !== 'function') return result;
			const rec = { called: false, run, fn: result };
			run.teardown = rec;
			return () => {
				if (rec.called) violate('INV-L', 'teardown-twice', `${nodeName(node)}`);
				rec.called = true;
				for (const n of descendants(run)) {
					const last = n.runs[n.runs.length - 1];
					if (last?.teardown && !last.teardown.called) violate('INV-L', 'child-teardown-after-parent', `${nodeName(n)} after ${nodeName(node)}`);
				}
				const ctx = inside('destroy') && !inside('flush') ? 'outside' : 'flush';
				frames.push({ kind: 'teardown', rec, writes: new Map(), ctx, valid: !errorEscaped && !reactionWrites, node });
				try {
					return result();
				} finally {
					frames.pop();
				}
			};
		};
		const create = kind === 'user' ? R0.effect : R0.pre;
		try {
			create(wrapped);
		} finally {
			node.creating = false;
		}
		if (kind === 'pre' && node.runs.length === 0) violate('INV-O', 'pre-not-sync', `${nodeName(node)} did not run in its creation`);
	}

	function checkTeardownRead(td, s, v) {
		const info = meta.get(s);
		if (info.type === 'derived' && ownerDead(info.owner) && info.owner.node !== td.node) return;
		let expected;
		if (td.ctx === 'outside') expected = truth(s);
		else {
			if (!td.valid) return;
			const view = (x) => {
				if (td.writes.has(x)) return td.writes.get(x);
				if (!snapshot.has(x)) throw SKIP;
				return snapshot.get(x);
			};
			expected = truth(s, view);
		}
		if (expected !== SKIP && expected !== v) {
			violate('INV-L2', td.ctx, `teardown of ${nodeName(td.node)} read ${nameOf(s)} = ${v}, expected ${expected}`);
		}
	}

	/**
	 * INV-E: the programs throw nothing themselves, so a flush may only end with effect_update_depth_exceeded (counted,
	 * not a violation: with teardown views some programs do keep invalidating effects)
	 */
	function onError(error) {
		if (error?.message === 'trace limit') return; // (INV-E:cut-off)
		const code = errorText(error).slice(6);
		if (code === 'effect_update_depth_exceeded') violate('INFO', 'depth-exceeded', code);
		else violate('INV-E', `error-${code.replace(/ /g, '-')}`, String(error?.message ?? error).slice(0, 120));
	}

	/** INV-G: after a flushSync() inside a reaction, every effect that is not running is up to date */
	function nestedCheck(caller) {
		for (const node of nodes) {
			if (node.kind === 'root' || !node.alive || node.stack.length > 0) continue;
			const last = node.runs[node.runs.length - 1];
			const what = last === undefined ? 'never-ran' : staleReads(last).length > 0 ? 'stale' : null;
			if (what !== null) afterNested.push({ node, runs: node.runs.length, what, caller, step });
		}
	}

	/** At a checkpoint: what became of the effects that a nested flushSync() left out of date */
	function resolveNested() {
		for (const x of afterNested) {
			const later = x.node.runs.length > x.runs ? 'ran-later' : !x.node.alive ? 'destroyed-later' : 'not-run-by-checkpoint';
			violate('INV-G', `nested-${x.what}-in-${x.caller}:${later}`, `${nodeName(x.node)} (${x.node.kind}) at a flushSync() in a ${x.caller} effect`);
		}
		afterNested = [];
	}

	/** INV-E for the flush that ends: without writes of reactions, no effect ran twice */
	function endFlush() {
		if (!flushWrites && !errorEscaped) {
			for (const [node, n] of runsInFlush) if (n > 1) violate('INV-E', 'ran-twice-without-writes', `${nodeName(node)} ran ${n} times`);
		}
		runsInFlush = new Map();
		flushWrites = false;
	}

	function checkpoint(kind) {
		resolveNested();
		for (const node of nodes) {
			if (node.kind === 'root' || !node.alive) continue;
			const sub = errorEscaped ? 'after-error' : '';
			const last = node.runs[node.runs.length - 1];
			if (last === undefined) {
				violate('INV-A', `never-ran${sub && '-' + sub}`, `${nodeName(node)} (${node.kind}) never ran, at ${kind}`);
				continue;
			}
			const stale = staleReads(last);
			if (stale.length > 0) {
				violate('INV-A', `stale${sub && '-' + sub}`, `${nodeName(node)}: ${stale.join(', ')}, at ${kind}, written by ${staleCause(last, node)}`);
			} else if (staleReads(last, true).length > 0) {
				// (not a violation: the carve-out of deriveds created by the run, recorded to count it)
				violate('CARVE-OUT', `owned-derived${sub && '-' + sub}`, `${nodeName(node)}: ${staleReads(last, true).join(', ')}, at ${kind}`);
			}
		}
		endFlush();
		reactionWrites = false;
		snapshot = new Map();
		for (const [s, info] of meta) if (info.type === 'source') snapshot.set(s, info.value);
	}

	return {
		R,
		violations,
		/** the log of the program: names the effects by their first event */
		log(x) {
			if (pure) return;
			const m = /^(e\d+) run$/.exec(String(x));
			const t = top();
			if (m && t?.kind === 'run' && t.node.name === null) t.node.name = m[1];
			if (/^(destroy|tick|read|end)/.test(String(x))) step++;
			rawLog(x);
		},
		escaped(error) {
			onError(error);
			errorEscaped = true;
		},
		/** at the end of a program that was not interrupted: every teardown has run */
		finish() {
			for (const node of nodes) {
				if (node.alive && node.kind !== 'root') continue;
				const last = node.runs[node.runs.length - 1];
				if (node.kind !== 'root' && last?.teardown && !last.teardown.called) {
					violate('INV-L', 'teardown-never-ran', `${nodeName(node)}`);
				}
			}
		}
	};
}

/**
 * The text of a program for the oracle: the model print, with names for the signals and a tick that waits until
 * every microtask has run.
 */
export function oracleText(modelText) {
	return modelText
		.replace(/(let|const) (\w+) = R\.state\(([^;]*)\);/g, `$1 $2 = R.state($3, '$2');`)
		.replace(/^(\s*)const (\w+) = R\.derived\((.*)\);$/gm, `$1const $2 = R.derived($3, '$2');`)
		.replace(/await Promise\.resolve\(\);/g, 'await R.tick();');
}
