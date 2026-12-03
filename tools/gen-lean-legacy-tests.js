#!/usr/bin/env node
// Generates conformance tests from the Lean model of legacy mode (SvelteLegacy,
// spec/93-annex-d-formal/11-legacy.md, sec-annex-d-legacy-tests).
//
//   node tools/gen-lean-legacy-tests.js [--count 60] [--on-count 30] [--seed 1] [--out DIR] [--clean]
//
// Two families of tests:
//
// * `reactive-NNN`: a random legacy component with `let` bindings, reactive statements that log
//   the values of their dependencies and assign bindings (`x = (a + b + k) % m`), and a button
//   whose successive clicks assign some of the bindings. The model (`svelte-model
//   legacy-reactive`) computes the order of OrderReactiveStatements, the statements that run at
//   initialization and at each flush with the values they read, and the values of the bindings
//   after each flush. Two fixed programs come first (see `fixed`). When the model reports a cycle, the test is a `compile-error` test for
//   `reactive_declaration_cycle`. A test whose order depends on the order of the dependencies of
//   a statement, which the specification does not define yet (step 5.b of
//   OrderReactiveStatements), gets `level: 'reference'`.
// * `on-NNN`: an element with an `on:click` directive with random modifiers, a second listener on
//   the same element and a listener on its parent, and a random list of click events on the
//   element or on its child. The model (`svelte-model legacy-on`) computes what each call of the
//   handler does; the test checks the handler calls, the other listeners and defaultPrevented.
//
// The model runs as `formal/lean/.lake/build/bin/svelte-model`, or through
// `lake env lean --run tools/lean-legacy-run.lean` when the executable is not built.

import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const lean = path.join(root, 'formal/lean');

const args = process.argv.slice(2);
const opt = (name, def) => {
	const i = args.indexOf(`--${name}`);
	return i >= 0 ? args[i + 1] : def;
};
const count = Number(opt('count', 60));
const onCount = Number(opt('on-count', 30));
const seed = Number(opt('seed', 1));
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-legacy')));
const clean = args.includes('--clean');

function rng(a) {
	return () => {
		a |= 0;
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

function runModel(command, inputs) {
	const exe = path.join(lean, '.lake/build/bin/svelte-model');
	const input = JSON.stringify(inputs);
	let text;
	let hasCommand = false;
	if (fs.existsSync(exe)) {
		try {
			hasCommand = execFileSync(exe, ['commands']).toString().includes(`"${command}"`);
		} catch {
			hasCommand = false;
		}
	}
	if (hasCommand) {
		text = '[' + inputs.map((i) => execFileSync(exe, [command], { input: JSON.stringify(i) }).toString().trim()).join(',') + ']';
	} else {
		text = execFileSync('lake', ['env', 'lean', '--run', '../../tools/lean-legacy-run.lean', command], {
			cwd: lean,
			input,
			maxBuffer: 1 << 26
		}).toString();
	}
	return JSON.parse(text);
}

/* ---------------------------------------------------------------- reactive statements */

const INPUTS = ['a', 'b', 'c'];
const DERIVED = ['p', 'q', 'r', 's'];

function genReactive(r) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const nIn = 2 + int(2);
	const nDer = 1 + int(4);
	const inputs = INPUTS.slice(0, nIn);
	const derived = DERIVED.slice(0, nDer);
	const cyclic = r() < 0.25;

	// Partition the derived bindings among the assigning statements (unique writers).
	const nAssigning = 1 + int(nDer);
	const owners = derived.map((_, i) => (i < nAssigning ? i : int(nAssigning)));
	// The statements, in a "dependency" order: an assigning statement j reads inputs and the
	// bindings of statements before it (and, rarely, a binding of its own: a self-dependency).
	const stmts = [];
	for (let j = 0; j < nAssigning; j++) {
		const assigns = derived.filter((_, i) => owners[i] === j);
		const earlier = derived.filter((_, i) => owners[i] < j);
		const later = derived.filter((_, i) => owners[i] > j);
		const pool = [...inputs, ...earlier];
		const deps = new Set();
		const nd = 1 + int(3);
		for (let k = 0; k < nd; k++) deps.add(pick(pool));
		if (r() < 0.2) deps.add(pick(assigns)); // self-dependency
		if (cyclic && later.length && r() < 0.7) deps.add(pick(later));
		stmts.push({ deps: [...deps], assigns });
	}
	const nLog = int(3);
	for (let j = 0; j < nLog; j++) {
		const deps = new Set();
		const nd = int(3);
		for (let k = 0; k < nd; k++) deps.add(pick([...inputs, ...derived]));
		stmts.push({ deps: [...deps], assigns: [] });
	}
	// Shuffle the dependencies of each statement and the source order of the statements.
	const shuffle = (xs) => {
		for (let i = xs.length - 1; i > 0; i--) {
			const k = int(i + 1);
			[xs[i], xs[k]] = [xs[k], xs[i]];
		}
		return xs;
	};
	for (const s of stmts) shuffle(s.deps);
	shuffle(stmts);
	// Bodies: each assigned binding x gets `x = (srcs... + k) % m`, srcs a non-empty subset of
	// the dependencies (an earlier assignment of the same body counts as a dependency: it is read).
	for (const s of stmts) {
		s.body = [];
		for (const x of s.assigns) {
			const readable = s.deps.filter((d) => !s.assigns.includes(d) || d === x || s.body.some((w) => w.target === d));
			let srcs = readable.filter(() => r() < 0.7);
			if (srcs.length === 0 && readable.length) srcs = [pick(readable)];
			// a source that is a binding assigned by this body must be a dependency (it is read)
			s.body.push({ target: x, srcs, add: int(4), modulo: r() < 0.4 ? 2 + int(3) : 0 });
		}
		// the dependencies are the bindings read: the logged ones and the sources
		for (const w of s.body) for (const d of w.srcs) if (!s.deps.includes(d)) s.deps.push(d);
	}
	const env = [...inputs.map((n) => [n, int(4)]), ...derived.map((n) => [n, 0])];
	const nSteps = 2 + int(3);
	const steps = [];
	for (let k = 0; k < nSteps; k++) {
		const ws = [];
		const n = 1 + int(2);
		for (let i = 0; i < n; i++) ws.push([pick(inputs), int(6)]);
		steps.push(ws);
	}
	return { stmts, env, steps, inputs, derived };
}

function reactiveSource(p) {
	const lines = [];
	lines.push('<script>');
	for (const [n, v] of p.env) lines.push(`\tlet ${n} = ${v};`);
	p.stmts.forEach((s, i) => {
		const log = [`'s${i}'`, ...s.deps].join(', ');
		const assigns = s.body.map((w) => {
			const sum = [...w.srcs, String(w.add)].join(' + ');
			return w.modulo ? `${w.target} = (${sum}) % ${w.modulo};` : `${w.target} = ${sum};`;
		});
		lines.push(`\t$: {`);
		lines.push(`\t\tconsole.log(${log});`);
		for (const a of assigns) lines.push(`\t\t${a}`);
		lines.push(`\t}`);
	});
	lines.push('\tconst steps = [');
	for (const ws of p.steps) lines.push(`\t\t() => { ${ws.map(([n, v]) => `${n} = ${v};`).join(' ')} },`);
	lines.push('\t];');
	lines.push('\tlet step = 0;');
	lines.push('</script>');
	lines.push('');
	const names = p.env.map(([n]) => n);
	lines.push(`<output>${names.map((n) => `${n}={${n}}`).join(' ')}</output>`);
	lines.push('<button on:click={() => steps[step++]()}>next</button>');
	return lines.join('\n') + '\n';
}

function reactiveTest(p, res, id, depOrder) {
	const header =
		'// Generated by tools/gen-lean-legacy-tests.js from the Lean model of legacy mode\n' +
		'// (formal/lean/SvelteLegacy, Annex D). Do not edit: regenerate.\n';
	if (res.error) {
		return (
			header +
			`import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.cycle'],
	description: ${JSON.stringify(`The dependency graph of the reactive statements has a cycle, which the model detects (generated from the Lean model, seed ${id})`)},
	kind: 'compile-error',
	error: { code: 'reactive_declaration_cycle' }
});
`
		);
	}
	const names = p.env.map(([n]) => n);
	const envText = res.env.map((snap) => snap.map(([n, v]) => `${n}=${v}`).join(' '));
	const logs = res.runs.map((runs) => runs.map((run) => (run.deps.length ? [`s${run.id}`, ...run.deps] : `s${run.id}`)));
	const spec = ['legacy.reactive.topological', 'legacy.reactive.initial-run', 'legacy.reactive.rerun', 'legacy.reactive.once-per-flush', 'legacy.reactive.dependencies', 'legacy.reactive.server'];
	if (p.stmts.some((s) => s.assigns.some((a) => s.deps.includes(a)))) spec.push('legacy.reactive.self-invalidation');
	// The order of OrderReactiveStatements of this program depends on the order of the
	// dependencies of a statement (step 5.b), which the specification does not define yet; the
	// generator uses the order of first reference, as the reference implementation does.
	const level = depOrder
		? `
	// The order of the reactive statements depends on the order of the dependencies of a
	// statement (sec-orderreactivestatements step 5.b), which the specification does not define
	// yet: first reference in the statement, as in the reference implementation.
	level: 'reference',`
		: '';
	return (
		header +
		`import { defineTest } from '#harness';

/** The statements that run at initialization and at each flush, each with the values of its
 *  dependencies that it reads (the order of OrderReactiveStatements is ${JSON.stringify(res.order.map((i) => 's' + i))}). */
const runs = ${JSON.stringify(logs)};

/** The values of ${names.join(', ')} after each flush. */
const values = ${JSON.stringify(envText)};

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`Reactive statements run in the order of OrderReactiveStatements, at most once per flush, when a dependency changed (generated from the Lean model, seed ${id})`)},
	kind: 'runtime',${level}
	html: ${JSON.stringify(`<output>${envText[0]}</output><button>next</button>`)},

	test({ target, assert, flushSync, logs }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		assert.deepEqual(logs, runs[0]);
		assert.htmlEqual(output.innerHTML, values[0]);
		for (let i = 1; i < runs.length; i++) {
			const seen = logs.length;
			button.click();
			flushSync();
			assert.deepEqual(logs.slice(seen), runs[i], 'runs of flush ' + i);
			assert.htmlEqual(output.innerHTML, values[i], 'values after flush ' + i);
		}
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, runs[0]);
	}
});
`
	);
}

/* ---------------------------------------------------------------- on: modifiers */

const MODS = ['preventDefault', 'stopPropagation', 'stopImmediatePropagation', 'once', 'self', 'trusted'];

function genOn(r) {
	const int = (n) => Math.floor(r() * n);
	const mods = [];
	const n = 1 + int(3);
	for (let i = 0; i < n; i++) {
		// `trusted` rejects every event dispatched by a script, so use it rarely
		let m = MODS[int(MODS.length)];
		if (m === 'trusted' && r() < 0.6) m = 'self';
		mods.push(m);
	}
	if (r() < 0.15) mods.push(mods[0]); // a repeated modifier
	const events = Array.from({ length: 2 + int(3) }, () => ({ atSelf: r() < 0.6, trusted: false }));
	return { mods, events };
}

function onSource(p) {
	return `<script>
	function handler() {
		console.log('handler');
	}
</script>

<div id="parent" on:click={() => console.log('parent')}>
	<div id="element" on:click|${p.mods.join('|')}={handler} on:click={() => console.log('later')}><span>child</span></div>
</div>
`;
}

function onTest(p, acts, id) {
	const expected = acts.map((a) => {
		const logs = [];
		if (a.includes('call')) logs.push('handler');
		if (!a.includes('stopImmediatePropagation')) logs.push('later');
		if (!a.includes('stopImmediatePropagation') && !a.includes('stopPropagation')) logs.push('parent');
		return { logs, prevented: a.includes('preventDefault') };
	});
	const spec = new Set(['legacy.on.modifier.order', 'legacy.on.multiple']);
	const req = {
		preventDefault: 'legacy.on.modifier.prevent-default',
		stopPropagation: 'legacy.on.modifier.stop-propagation',
		stopImmediatePropagation: 'legacy.on.modifier.stop-immediate-propagation',
		once: 'legacy.on.modifier.once',
		self: 'legacy.on.modifier.self',
		trusted: 'legacy.on.modifier.trusted'
	};
	for (const m of p.mods) spec.add(req[m]);
	if (new Set(p.mods).size !== p.mods.length) spec.add('legacy.on.modifier.duplicate');
	return `// Generated by tools/gen-lean-legacy-tests.js from the Lean model of legacy mode
// (formal/lean/SvelteLegacy, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The click events: on the element itself (true) or on its child (false). */
const events = ${JSON.stringify(p.events.map((e) => e.atSelf))};

/** For each event, the listeners called in order and whether the default action was prevented,
 *  from what the model says the handler does (${JSON.stringify(acts)}). */
const expected = ${JSON.stringify(expected)};

export default defineTest({
	spec: ${JSON.stringify([...spec])},
	description: ${JSON.stringify(`An on: directive with the modifiers ${p.mods.join('|')} behaves as OnDirectiveHandler (generated from the Lean model, seed ${id})`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<div id="parent"><div id="element"><span>child</span></div></div>',

	test({ target, assert, logs, window }) {
		const element = target.querySelector('#element');
		const child = target.querySelector('span');
		for (let i = 0; i < events.length; i++) {
			const seen = logs.length;
			const event = new window.MouseEvent('click', { bubbles: true, cancelable: true });
			(events[i] ? element : child).dispatchEvent(event);
			assert.deepEqual(logs.slice(seen), expected[i].logs, 'listeners of event ' + i);
			assert.equal(event.defaultPrevented, expected[i].prevented, 'defaultPrevented of event ' + i);
		}
	}
});
`;
}

/* ---------------------------------------------------------------- main */

/** Two fixed programs: statements that no dependency orders do not keep their source order when
 *  a later one is a prerequisite of an earlier one (`$: console.log(x); $: console.log();
 *  $: x = 1;` runs s2, s0, s1), and the prerequisites of a statement are visited in the order of
 *  its dependencies (`$: console.log(y, x); $: x = 1; $: y = 2;` runs s2, s1, s0). */
const fixed = [
	{
		stmts: [
			{ deps: ['x'], assigns: [], body: [] },
			{ deps: [], assigns: [], body: [] },
			{ deps: [], assigns: ['x'], body: [{ target: 'x', srcs: [], add: 1, modulo: 0 }] }
		],
		env: [['x', 0]],
		steps: [[['x', 5]]]
	},
	{
		stmts: [
			{ deps: ['y', 'x'], assigns: [], body: [] },
			{ deps: [], assigns: ['x'], body: [{ target: 'x', srcs: [], add: 1, modulo: 0 }] },
			{ deps: [], assigns: ['y'], body: [{ target: 'y', srcs: [], add: 2, modulo: 0 }] }
		],
		env: [['x', 0], ['y', 0]],
		steps: [[['y', 7]]]
	}
];

const r = rng(seed);
const reactive = [...fixed, ...Array.from({ length: count }, () => genReactive(r))];
const ons = Array.from({ length: onCount }, () => genOn(r));
const resR = runModel(
	'legacy-reactive',
	reactive.map((p) => ({ stmts: p.stmts.map(({ deps, assigns, body }) => ({ deps, assigns, body })), env: p.env, steps: p.steps }))
);
const resO = runModel('legacy-on', ons);

// Every run is an instance of the run-time theorems: the model checks their hypotheses
// (`hypCheck`, theorem `tiny_hyp`).
resR.forEach((res, i) => {
	if (!res.error && res.hyp !== true) throw new Error(`reactive program ${i} violates the hypotheses of the theorems`);
});

// Which programs have an order that depends on the order of the dependencies of a statement
// (sec-orderreactivestatements step 5.b): run the model again with the dependencies of each
// statement reversed, of all statements reversed, and shuffled a few times (with a separate
// random stream, so that the tests themselves do not change), and compare the orders.
const rv = rng(seed + 7919);
const shuffled = (xs) => {
	const ys = [...xs];
	for (let i = ys.length - 1; i > 0; i--) {
		const k = Math.floor(rv() * (i + 1));
		[ys[i], ys[k]] = [ys[k], ys[i]];
	}
	return ys;
};
const variants = [];
reactive.forEach((p, i) => {
	const base = p.stmts.map(({ deps, assigns, body }) => ({ deps, assigns, body }));
	const add = (stmts) => variants.push({ i, input: { stmts, env: p.env, steps: [] } });
	base.forEach((_, j) => add(base.map((s, k) => (k === j ? { ...s, deps: [...s.deps].reverse() } : s))));
	add(base.map((s) => ({ ...s, deps: [...s.deps].reverse() })));
	for (let t = 0; t < 4; t++) add(base.map((s) => ({ ...s, deps: shuffled(s.deps) })));
});
const resV = runModel(
	'legacy-reactive',
	variants.map((v) => v.input)
);
const depOrder = reactive.map(() => false);
variants.forEach((v, k) => {
	if (resR[v.i].error) return;
	if (JSON.stringify(resV[k].order) !== JSON.stringify(resR[v.i].order)) depOrder[v.i] = true;
});

if (clean) fs.rmSync(out, { recursive: true, force: true });
const pad = (i) => String(i).padStart(3, '0');
let cycles = 0;
reactive.forEach((p, i) => {
	const dir = path.join(out, `reactive-${pad(i)}`);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), reactiveSource(p));
	fs.writeFileSync(path.join(dir, 'test.js'), reactiveTest(p, resR[i], `${seed}/reactive/${i}`, depOrder[i]));
	if (resR[i].error) cycles++;
});
ons.forEach((p, i) => {
	const dir = path.join(out, `on-${pad(i)}`);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), onSource(p));
	fs.writeFileSync(path.join(dir, 'test.js'), onTest(p, resO[i], `${seed}/on/${i}`));
});
const dependent = depOrder.flatMap((d, i) => (d ? [`reactive-${pad(i)}`] : []));
console.log(`wrote ${reactive.length} reactive tests (${cycles} with a cycle) and ${ons.length} on: tests to ${path.relative(root, out)}`);
console.log(`tests whose order depends on the order of dependencies (level 'reference'): ${dependent.join(', ') || 'none'}`);
