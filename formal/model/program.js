// Random reactive programs for the differential tester (Annex D.2): a small abstract syntax, a seeded generator,
// and a printer that prints a program either as a Svelte module (runes) or as a call sequence of the model.

// -------------------------------------------------------------------------------------------------------------
// Deterministic PRNG (mulberry32)

function rng(seed) {
	let a = seed >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		next,
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (list) => list[Math.floor(next() * list.length)],
		chance: (p) => next() < p
	};
}

// -------------------------------------------------------------------------------------------------------------
// Program generator
//
// Expr  ::= {t:'lit', v} | {t:'sig', n} | {t:'add', a, b} | {t:'cond', c, a, b} | {t:'untrack', e}
// Stmt  ::= {t:'read', e} | {t:'write', n, mode, e?} | {t:'if', c, a, b} | {t:'untrack', body}
//         | {t:'effect', kind, id, body, teardown} | {t:'local', n, e} | {t:'state', n, v} | {t:'flush'}
// Step  ::= {t:'set', n, v} | {t:'flush'} | {t:'read', n} | {t:'destroy', r} | {t:'flushFn', body} | {t:'tick'}

export function generate(seed, { multiRoot = false } = {}) {
	const r = rng(seed);
	let effectCount = 0;
	let localCount = 0;

	const nSources = r.int(1, 4);
	const sources = Array.from({ length: nSources }, () => r.int(0, 3));
	const sourceNames = sources.map((_, i) => `s${i}`);
	// (Programs with two independent effect roots are only generated with --multi-root: the relative order of
	// independent effect trees in a flush depends on the order of [[Reactions]], which the reference does not keep,
	// see 02-model.md.) The PRNG is drawn from either way, so that a seed gives the same program otherwise.
	const nRoots = r.chance(0.25) && multiRoot ? 2 : 1;

	const genExpr = (env, depth) => {
		const x = r.next();
		if (depth <= 0 || x < 0.35) {
			if (env.length === 0 || r.chance(0.12)) return { t: 'lit', v: r.int(0, 4) };
			return { t: 'sig', n: r.pick(env) };
		}
		if (x < 0.65) return { t: 'add', a: genExpr(env, depth - 1), b: genExpr(env, depth - 1) };
		if (x < 0.88) {
			return { t: 'cond', c: genExpr(env, depth - 1), a: genExpr(env, depth - 1), b: genExpr(env, depth - 1) };
		}
		return { t: 'untrack', e: genExpr(env, depth - 1) };
	};

	// deriveds: outer ones (owner null) and per-root ones (owner: the root effect)
	const deriveds = [];
	const outerEnv = [...sourceNames];
	const rootEnvs = Array.from({ length: nRoots }, () => []);
	const nDeriveds = r.int(0, 5);
	for (let i = 0; i < nDeriveds; i++) {
		const scope = r.chance(0.4) ? 'outer' : r.int(0, nRoots - 1);
		const env = scope === 'outer' ? outerEnv : [...outerEnv, ...rootEnvs[scope]];
		deriveds.push({ n: `d${i}`, scope, e: genExpr(env, r.int(1, 3)) });
		if (scope === 'outer') outerEnv.push(`d${i}`);
		else rootEnvs[scope].push(`d${i}`);
	}

	const genWrite = (env, wenv) => {
		const n = r.pick(wenv);
		const mode = r.pick(['max', 'max-untracked', 'inc', 'inc-untracked', 'same', 'same-untracked']);
		return { t: 'write', n, mode, e: mode.startsWith('max') ? genExpr(env, 1) : undefined };
	};

	let stateCount = 0;
	const genBody = (env, wenv, depth, budget, inEffect) => {
		const body = [];
		env = [...env];
		wenv = [...wenv];
		const count = r.int(1, budget);
		for (let i = 0; i < count; i++) {
			const x = r.next();
			if (x < 0.36 || env.length === 0) {
				body.push({ t: 'read', e: genExpr(env, r.int(0, 2)) });
			} else if (x < 0.5 && inEffect) {
				body.push(genWrite(env, wenv));
			} else if (x < 0.6) {
				body.push({
					t: 'if',
					c: genExpr(env, 1),
					a: genBody(env, wenv, depth - 1, 2, inEffect),
					b: r.chance(0.5) ? genBody(env, wenv, depth - 1, 2, inEffect) : []
				});
			} else if (x < 0.68) {
				body.push({ t: 'untrack', body: genBody(env, wenv, depth - 1, 2, inEffect) });
			} else if (x < 0.76 && inEffect) {
				const n = `l${localCount++}`;
				body.push({ t: 'local', n, e: genExpr(env, r.int(1, 2)) });
				env.push(n);
			} else if (x < 0.8 && inEffect) {
				// a source created by the run of an effect (owned by the run, sec-reactivity-owned-sources)
				const n = `ls${stateCount++}`;
				body.push({ t: 'state', n, v: r.int(0, 3) });
				env.push(n);
				wenv.push(n);
			} else if (x < 0.815 && inEffect) {
				body.push({ t: 'flush' });
			} else if (depth > 0) {
				body.push(genEffect(env, wenv, depth - 1));
			} else {
				body.push({ t: 'read', e: genExpr(env, 1) });
			}
		}
		return body;
	};

	const genTeardown = (env, wenv) => {
		const body = [];
		const count = r.int(0, 2);
		for (let i = 0; i < count; i++) {
			if (r.chance(0.15)) body.push(genWrite(env, wenv));
			else body.push({ t: 'read', e: genExpr(env, r.int(0, 2)) });
		}
		return body;
	};

	const genEffect = (env, wenv, depth) => {
		const id = `e${effectCount++}`;
		const kind = r.chance(0.3) ? 'pre' : 'user';
		const body = genBody(env, wenv, depth, 4, true);
		const teardown = r.chance(0.5) ? genTeardown(env, wenv) : null;
		return { t: 'effect', kind, id, body, teardown };
	};

	const roots = rootEnvs.map((renv) => {
		const env = [...outerEnv, ...renv];
		const body = [];
		const n = r.int(1, 4);
		for (let i = 0; i < n; i++) {
			if (r.chance(0.15)) body.push({ t: 'read', e: genExpr(env, 1) });
			else body.push(genEffect(env, sourceNames, r.int(0, 2)));
		}
		return { body };
	});

	const steps = [];
	const nSteps = r.int(2, 12);
	const allDeriveds = deriveds.map((d) => d.n);
	const destroyed = new Set();
	const genSet = () => ({ t: 'set', n: r.pick(sourceNames), v: r.int(0, 4) });
	for (let i = 0; i < nSteps; i++) {
		const x = r.next();
		if (x < 0.42) steps.push(genSet());
		else if (x < 0.68) steps.push({ t: 'flush' });
		else if (x < 0.8 && allDeriveds.length > 0) steps.push({ t: 'read', n: r.pick(allDeriveds) });
		else if (x < 0.86) steps.push({ t: 'tick' });
		else if (x < 0.93) steps.push({ t: 'flushFn', body: Array.from({ length: r.int(1, 2) }, genSet) });
		else {
			const k = r.int(0, nRoots - 1);
			if (!destroyed.has(k)) {
				destroyed.add(k);
				steps.push({ t: 'destroy', r: k });
			} else steps.push({ t: 'flush' });
		}
	}

	return { seed, sources, deriveds, roots, steps };
}

// -------------------------------------------------------------------------------------------------------------
// Printer: one tree, two targets. `runes` prints a `.svelte.js` module; `model` prints the body of an async function
// with parameters (R, log), where R holds the operations of the model.

export function print(program, mode) {
	const runes = mode === 'runes';
	const out = [];
	const read = (n) => (runes ? n : `R.get(${n})`);
	const fn = {
		state: runes ? '$state' : 'R.state',
		derived: runes ? '$derived.by' : 'R.derived',
		effect: runes ? '$effect' : 'R.effect',
		pre: runes ? '$effect.pre' : 'R.pre',
		root: runes ? '$effect.root' : 'R.root',
		untrack: runes ? 'untrack' : 'R.untrack',
		flushSync: runes ? 'flushSync' : 'R.flushSync'
	};
	const write = (n, v) => (runes ? `${n} = ${v};` : `R.set(${n}, ${v});`);

	const expr = (e) => {
		switch (e.t) {
			case 'lit':
				return String(e.v);
			case 'sig':
				return read(e.n);
			case 'add':
				return `((${expr(e.a)} + ${expr(e.b)}) % 5)`;
			case 'cond':
				return `(${expr(e.c)} % 2 ? ${expr(e.a)} : ${expr(e.b)})`;
			case 'untrack':
				return `${fn.untrack}(() => ${expr(e.e)})`;
		}
		throw new Error(e.t);
	};

	const stmts = (list, label, indent, counter) => {
		const pad = '\t'.repeat(indent);
		for (const s of list) {
			switch (s.t) {
				case 'read':
					out.push(`${pad}log('${label}.${counter.i++} ' + ${expr(s.e)});`);
					break;
				case 'write': {
					const cur = s.mode.endsWith('untracked') ? `${fn.untrack}(() => ${read(s.n)})` : read(s.n);
					if (s.mode.startsWith('max')) {
						out.push(`${pad}{ const v = ${expr(s.e)}; if (${cur} < v) ${write(s.n, 'v')} }`);
					} else if (s.mode.startsWith('inc')) {
						out.push(`${pad}{ const c = ${cur}; if (c < 4) ${write(s.n, 'c + 1')} }`);
					} else {
						out.push(`${pad}${write(s.n, cur)}`);
					}
					break;
				}
				case 'if':
					out.push(`${pad}if (${expr(s.c)} % 2) {`);
					stmts(s.a, label, indent + 1, counter);
					out.push(`${pad}} else {`);
					stmts(s.b, label, indent + 1, counter);
					out.push(`${pad}}`);
					break;
				case 'untrack':
					out.push(`${pad}${fn.untrack}(() => {`);
					stmts(s.body, label, indent + 1, counter);
					out.push(`${pad}});`);
					break;
				case 'state':
					out.push(`${pad}let ${s.n} = ${fn.state}(${s.v});`);
					break;
				case 'flush':
					out.push(`${pad}${fn.flushSync}();`);
					break;
				case 'local':
					out.push(`${pad}const ${s.n} = ${fn.derived}(() => { log('${s.n} eval'); return ${expr(s.e)}; });`);
					break;
				case 'effect': {
					out.push(`${pad}${s.kind === 'pre' ? fn.pre : fn.effect}(() => {`);
					out.push(`${pad}\tlog('${s.id} run');`);
					stmts(s.body, s.id, indent + 1, { i: 0 });
					if (s.teardown !== null) {
						out.push(`${pad}\treturn () => {`);
						out.push(`${pad}\t\tlog('${s.id} teardown');`);
						stmts(s.teardown, `${s.id}.td`, indent + 2, { i: 0 });
						out.push(`${pad}\t};`);
					}
					out.push(`${pad}});`);
					break;
				}
				default:
					throw new Error(s.t);
			}
		}
	};

	if (runes) {
		out.push(`import { flushSync, untrack } from 'svelte';`);
		out.push(`export async function run(log) {`);
	}
	program.sources.forEach((v, i) => out.push(`\tlet s${i} = ${fn.state}(${v});`));
	out.push(`\tconst D = {};`);
	const derivedDecl = (d, pad) => {
		out.push(`${pad}const ${d.n} = ${fn.derived}(() => { log('${d.n} eval'); return ${expr(d.e)}; });`);
		out.push(`${pad}D.${d.n} = () => ${read(d.n)};`);
	};
	for (const d of program.deriveds) if (d.scope === 'outer') derivedDecl(d, '\t');
	program.roots.forEach((root, k) => {
		out.push(`\tconst stop${k} = ${fn.root}(() => {`);
		for (const d of program.deriveds) if (d.scope === k) derivedDecl(d, '\t\t');
		stmts(root.body, `r${k}`, 2, { i: 0 });
		out.push(`\t});`);
	});
	for (const step of program.steps) {
		switch (step.t) {
			case 'set':
				out.push(`\t${write(step.n, String(step.v))}`);
				break;
			case 'flush':
				out.push(`\t${fn.flushSync}();`);
				break;
			case 'read':
				out.push(`\tlog('read ${step.n} ' + D.${step.n}());`);
				break;
			case 'destroy':
				out.push(`\tlog('destroy r${step.r}'); stop${step.r}();`);
				break;
			case 'tick':
				out.push(`\tlog('tick'); await Promise.resolve();`);
				break;
			case 'flushFn':
				out.push(`\t${fn.flushSync}(() => {`);
				for (const s of step.body) out.push(`\t\t${write(s.n, String(s.v))}`);
				out.push(`\t});`);
				break;
		}
	}
	out.push(`\tlog('end'); ${fn.flushSync}();`);
	program.roots.forEach((_, k) => {
		if (!program.steps.some((s) => s.t === 'destroy' && s.r === k)) out.push(`\tstop${k}();`);
	});
	out.push(`\t${fn.flushSync}();`);
	if (runes) out.push(`}`);
	return out.join('\n');
}


/** Whether every signal a program reads is declared where it is read (removing statements can break this). */
export function wellScoped(program) {
	const sources = program.sources.map((_, i) => `s${i}`);
	const exprOk = (e, env) => {
		switch (e.t) {
			case 'lit':
				return true;
			case 'sig':
				return env.includes(e.n);
			case 'add':
				return exprOk(e.a, env) && exprOk(e.b, env);
			case 'cond':
				return exprOk(e.c, env) && exprOk(e.a, env) && exprOk(e.b, env);
			case 'untrack':
				return exprOk(e.e, env);
		}
		return false;
	};
	const bodyOk = (list, env) => {
		env = [...env];
		for (const s of list) {
			if (s.t === 'read' && !exprOk(s.e, env)) return false;
			if (s.t === 'write' && !(env.includes(s.n) && (s.e === undefined || exprOk(s.e, env)))) return false;
			if (s.t === 'state') env.push(s.n);
			if (s.t === 'if' && !(exprOk(s.c, env) && bodyOk(s.a, env) && bodyOk(s.b, env))) return false;
			if (s.t === 'untrack' && !bodyOk(s.body, env)) return false;
			if (s.t === 'local') {
				if (!exprOk(s.e, env)) return false;
				env.push(s.n);
			}
			if (s.t === 'effect' && !(bodyOk(s.body, env) && (s.teardown === null || bodyOk(s.teardown, env)))) {
				return false;
			}
		}
		return true;
	};
	const outer = [...sources];
	const perRoot = program.roots.map(() => []);
	for (const d of program.deriveds) {
		const env = d.scope === 'outer' ? outer : [...outer, ...perRoot[d.scope]];
		if (!exprOk(d.e, env)) return false;
		(d.scope === 'outer' ? outer : perRoot[d.scope]).push(d.n);
	}
	const all = program.deriveds.map((d) => d.n);
	if (program.steps.some((s) => s.t === 'read' && !all.includes(s.n))) return false;
	return program.roots.every((root, k) => bodyOk(root.body, [...outer, ...perRoot[k]]));
}

