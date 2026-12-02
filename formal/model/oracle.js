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
// Checks (ids of the invariants of the specification review):
//   INV-A   at every checkpoint (an outermost flushSync() that returns, and a settled tick), every live effect has run,
//           and every signal its last run read (tracked) still has the value it read. Sub-kinds: never-ran, stale,
//           and after-error when an exception escaped before.
//   INV-BC  every read outside a teardown returns the truth (reads in reactions and outside them). A derived whose
//           owner effect is gone is skipped (derived_inert).
//   INV-C2  a derived is not evaluated again while none of the signals its last evaluation read changed since that
//           evaluation started, and never inside a write.
//   INV-D   an effect does not run again while none of the signals its last run read changed since that run started
//           (a derived changes when it is evaluated to another value).
//   INV-B2  an effect does not run while one of its ancestor effects (not running) is stale.
//   INV-E   between two checkpoints in which no reaction wrote a changed value, no effect runs twice in a flush.
//   INV-F   no effect runs and no derived is evaluated inside a write.
//   INV-L   a teardown runs at most once, before the next run of its effect and after the teardowns of the effects its
//           run created; a dead effect never runs again; every teardown has run when the program ends.
//   INV-L2  a teardown run by a flush sees the values from before the batch, plus its own writes (only checked while
//           no reaction has written a changed value since the last checkpoint, so that the batch is the writes since
//           the last checkpoint); a teardown run by destroying a root outside a flush sees the truth.
//   INV-O   a user effect does not run inside the call that creates it; a pre effect does.
//   INV-H   untrack(fn) calls fn once and returns its result.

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
	let snapshot = new Map();
	let runsInFlush = new Map();
	let step = 0;
	let effectCount = 0;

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
		if (info.type === 'source') return view(s);
		if (pureMemo.has(s)) return pureMemo.get(s);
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

	function staleReads(run) {
		const out = [];
		for (const r of run.reads) {
			if (r.owned) continue;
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
			meta.set(s, { type: 'source', name: name ?? `src${meta.size}`, value: v, changes: [], ownerRun: run });
			if (run !== null) run.owned.add(s);
			return s;
		},

		derived(f, name) {
			const info = { type: 'derived', name: name ?? `der${meta.size}`, f, value: undefined, changes: [], last: null, owner: ownerRun() };
			const wrapped = () => {
				if (inside('set')) violate('INV-F', 'derived-in-write', `${info.name} evaluated inside a write`);
				const td = teardownFrame() !== null;
				if (!td && info.last !== null && !inside('set')) {
					const legit = info.last.reads.some((r) => {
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
			const v = R0.get(s);
			clock++;
			const t = top();
			const info = meta.get(s);
			if (t?.kind === 'run' && t.node !== null) t.run.reads.push({ s, v, owned: t.run.owned.has(s), ownedDerived: t.run.ownedDeriveds.has(s) });
			else if (t?.kind === 'eval') t.rec.reads.push({ s, v });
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
				if (inReaction()) reactionWrites = true;
			}
			const td = teardownFrame();
			if (td !== null) td.writes.set(s, v);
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
			frames.push({ kind: 'flush' });
			let ok = false;
			try {
				const result = f === undefined ? R0.flushSync() : R0.flushSync(f);
				ok = true;
				return result;
			} catch (e) {
				errorEscaped = true;
				throw e;
			} finally {
				frames.pop();
				if (outer && ok) checkpoint('flushSync');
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
					const self = last.reads.some((r) => last.writes.has(r.s));
					violate('INV-B2', self ? 'parent-self-invalidated' : 'parent-stale', `${nodeName(node)} ran while ${nodeName(a)} is stale (${stale.join(', ')})`);
				}
			}
			if (inFlush()) runsInFlush.set(node, (runsInFlush.get(node) ?? 0) + 1);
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

	function checkpoint(kind) {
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
				const ownedDerived = last.reads.some((r) => r.ownedDerived && truth(r.s) !== r.v);
				violate('INV-A', `stale${ownedDerived ? '-owned-derived' : ''}${sub && '-' + sub}`, `${nodeName(node)}: ${stale.join(', ')}, at ${kind}`);
			}
		}
		if (!reactionWrites && !errorEscaped) {
			for (const [node, n] of runsInFlush) if (n > 1) violate('INV-E', 'ran-twice-without-writes', `${nodeName(node)} ran ${n} times`);
		}
		runsInFlush = new Map();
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
		escaped() {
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
