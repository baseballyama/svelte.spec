#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-02) for the values and the
 * evaluations of async expressions and async deriveds and for `$effect.pending()`, from the Lean
 * model of asynchronous reactivity (formal/lean/SvelteAsync/Pkg08Async02*.lean, `svelte-model
 * pkg-08-async-02`):
 *
 * - value-*: operands of `await` that are native promises, thenables that are not promises, and
 *   values that are not thenables (async.expr.value, async.expr.update, async.derived.value);
 * - script-*: scripts of two to four steps, async deriveds and plain top-level awaits (`await e;` and
 *   `let a = await e;`, which the model has as expressions that read nothing): each one is evaluated
 *   for the first time after the earlier ones have settled (async.script.sequential);
 * - independent-*: updates that affect several created async deriveds, which are all evaluated at
 *   once (async.derived.independent);
 * - equal-*: async deriveds of which several requests have the same outcome: an outcome equal to the
 *   current value starts no evaluation of the readers (async.derived.equal). Programs are cut where an
 *   open batch gives the derived another current value: there the model starts the readers again, which
 *   the requirement forbids (`Examples.equal_in_batch_restarts` in Pkg08Async02Examples.lean);
 * - pending-*: nested boundaries with and without a `pending` snippet, with `$effect.pending()` in
 *   the root content and in every boundary (async.effect-pending.count, async.effect-pending.root);
 * - component-*: a component with script steps inside a boundary: the later evaluations of its async
 *   deriveds count for that boundary, and not for the root (async.effect-pending.count).
 *
 * Every test checks, after the mount and after every input, the DOM, `$effect.pending()` where it is
 * read, and the evaluations that the input started (the calls in the operands, in any order).
 *
 * A program is cut before the first input for which the model and the specification can differ, or for
 * which the result is implementation-defined (`cutAt`; Annex D, sec-annex-d-async).
 *
 *   node tools/lean-packages/08-async-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-08-async-02';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');
const PER_FAMILY = 16;

/** @param {number} a */
function rng(a) {
	return () => {
		a |= 0;
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

// ---- programs -----------------------------------------------------------------------------------

/**
 * An expression: `{src}`, `{der}`, `{asy}`, `{lit}`, `{add: [a, b]}`, `{ite: [c, a, b]}`. A literal can
 * have a `text`, the expression of the component that has this value when it is evaluated.
 */
/** @typedef {any} Expr */

/** @param {Expr} e @returns {string} */
function js(e) {
	if ('text' in e) return e.text;
	if ('src' in e) return `s${e.src}`;
	if ('der' in e) return `d${e.der}`;
	if ('asy' in e) return `a${e.asy}`;
	if ('lit' in e) return String(e.lit);
	if ('add' in e) return `(${js(e.add[0])} + ${js(e.add[1])})`;
	return `(${js(e.ite[0])} ? ${js(e.ite[1])} : ${js(e.ite[2])})`;
}

/** @param {any} node */
const bold = (node) => ({ el: 'b', children: [node] });

/**
 * A random program.
 * @param {() => number} r
 * @param {{ steps: number, boundaries: number, operands?: boolean, mod?: boolean, own?: boolean, plainSteps?: boolean, child?: boolean }} o
 *   the number of async deriveds; the number of boundaries; whether operands other than promises
 *   occur; whether requests share outcomes; whether every async derived reads only sources; whether
 *   some steps are plain awaits; whether the script is that of a component in boundary 1
 */
function program(r, o) {
	const int = (/** @type {number} */ n) => Math.floor(r() * n);
	const nS = 2 + int(2);
	const nD = int(3);
	const nAD = o.steps;
	/** the steps that bind no variable (`await e;`) @type {Set<number>} */
	const unbound = new Set();
	const bound = (/** @type {number} */ n) => Array.from({ length: n }, (_, k) => k).filter((k) => !unbound.has(k));
	/** @param {number} der @param {number} asy @param {number} depth @returns {Expr} */
	const expr = (der, asy, depth) => {
		const x = r();
		if (depth > 0 && x < 0.3) return { add: [expr(der, asy, depth - 1), expr(der, asy, depth - 1)] };
		if (depth > 0 && x < 0.4) return { ite: [expr(der, 0, 0), expr(der, asy, 0), expr(der, asy, 0)] };
		const y = r();
		const readable = bound(asy);
		if (readable.length > 0 && y < 0.35) return { asy: readable[int(readable.length)] };
		if (der > 0 && y < 0.55) return { der: int(der) };
		return { src: int(nS) };
	};
	const deriveds = Array.from({ length: nD }, (_, k) => expr(k, 0, 1));
	/** @type {any[]} */
	const boundaries = [{}];
	for (let B = 1; B <= o.boundaries; B++) boundaries.push({ parent: int(B), pending: r() < 0.5 });
	/** @type {any[]} */
	const asyncs = [];
	const operand = () => {
		const x = r();
		if (!o.operands) return {};
		if (x < 0.3) return { plain: 'all' };
		if (x < 0.5) return { plain: 'even' };
		return x < 0.75 ? { thenable: true } : {};
	};
	const gate = (/** @type {number} */ n) => Array.from({ length: n }, (_, g) => g);
	const home = o.child ? 1 : 0;
	/** @param {number} B @returns {boolean} whether boundary `B` is in the component with the script */
	const inside = (B) => B === home || (B !== 0 && inside(boundaries[B].parent));
	for (let j = 0; j < nAD; j++) {
		if (o.plainSteps && r() < 0.4) {
			// a plain await reads the initial value of a source once, and does not depend on it
			if (r() < 0.5) unbound.add(j);
			const e = r() < 0.5 ? { lit: 0, text: `s${int(nS)}` } : { lit: 1 + int(5) };
			asyncs.push({ expr: e, gate: gate(j), boundary: home, script: true, await: unbound.has(j) ? 'statement' : 'variable', ...operand() });
			continue;
		}
		// several deriveds that depend on one source are the interesting case of `own`
		const e = o.own ? (r() < 0.6 ? { src: 0 } : expr(nD, 0, 1)) : expr(nD, j, 1);
		asyncs.push({ expr: e, gate: gate(j), boundary: home, script: true, ...(o.mod ? { mod: 1 + int(3) } : {}), ...operand() });
	}
	const nAT = o.mod ? 1 + int(2) : o.boundaries > 0 ? 2 + int(3) : 1 + int(3);
	for (let j = 0; j < nAT; j++) {
		if (o.child) {
			const B = int(o.boundaries + 1);
			const n = inside(B) ? nAD : 0;
			asyncs.push({ expr: expr(nD, n, 1), gate: gate(n), boundary: B });
			continue;
		}
		const e = o.mod && r() < 0.7 ? { add: [{ asy: int(nAD) }, { lit: 1 + int(5) }] } : expr(nD, nAD, 1);
		asyncs.push({ expr: e, gate: gate(nAD), boundary: int(o.boundaries + 1), ...operand() });
	}
	/** @type {any[][]} */
	const content = boundaries.map(() => []);
	for (let i = 0; i < nS; i++) content[0].push(bold({ tag: { src: i } }));
	for (const k of bound(nAD)) content[home].push(bold({ tag: { asy: k } }));
	for (let k = int(3); k > 0; k--) {
		const B = int(o.boundaries + 1);
		content[B].push(bold({ tag: expr(nD, inside(B) ? nAD : 0, 1) }));
	}
	asyncs.forEach((a, j) => {
		if (j >= nAD) content[a.boundary].push(bold({ await: j }));
	});
	/** @param {number} B @returns {any} */
	const tree = (B) => {
		const kids = [...content[B]];
		for (let C = 1; C <= o.boundaries; C++) if (boundaries[C].parent === B) kids.push({ boundary: C, children: [tree(C)] });
		return B === 0 ? kids : { el: 'div', children: kids };
	};
	const top = tree(0);
	const template = [{ el: 'p', children: top.filter((/** @type {any} */ n) => 'el' in n) }, ...top.filter((/** @type {any} */ n) => 'boundary' in n)];
	const next = Array.from({ length: nS }, () => 1);
	const writes = () => {
		/** @type {number[][]} */
		const ws = [];
		for (let k = 1 + int(2); k > 0; k--) {
			const i = o.own && r() < 0.5 ? 0 : int(nS);
			if (!ws.some((w) => w[0] === i)) ws.push([i, next[i]++ * 10 + i]);
		}
		return ws;
	};
	/** @type {any[]} */
	const inputs = [];
	for (let j = 0; j < asyncs.length; j++) inputs.push({ pick: int(3) });
	for (let k = 0; k < 14; k++) inputs.push(r() < 0.35 ? { update: writes() } : { pick: int(4) });
	return { sources: Array(nS).fill(0), deriveds, asyncs, boundaries, template, inputs, ...(o.child ? { child: true } : {}) };
}

// ---- the component ------------------------------------------------------------------------------

const COUNT = '<i class="c">{$effect.pending()}</i>';

/** @param {any} p @param {any[]} nodes @param {boolean} top @returns {string} */
function markup(p, nodes, top = true) {
	return nodes
		.map((n, k) => {
			if ('tag' in n) return `{${js(n.tag)}}`;
			if ('await' in n) return `{await q(${n.await}, ${js(p.asyncs[n.await].expr)})}`;
			if ('el' in n) return `<${n.el}>${top && k === 0 ? COUNT : ''}${markup(p, n.children, false)}</${n.el}>`;
			const pending = p.boundaries[n.boundary].pending ? `{#snippet pending()}<i>p${n.boundary}</i>{/snippet}` : '';
			const content = p.child && n.boundary === 1 ? `<Child ${childProps(p).map((x) => `{${x}}`).join(' ')} />` : boundaryContent(p, n);
			return `<svelte:boundary>${content}${pending}</svelte:boundary>`;
		})
		.join('');
}

/** @param {any} p @param {any} n */
const boundaryContent = (p, n) => markup(p, n.children, false).replace('<div>', `<div>${COUNT}`);

/** The props of the component in boundary 1. @param {any} p @returns {string[]} */
const childProps = (p) => ['q', ...p.sources.map((/** @type {any} */ _, /** @type {number} */ i) => `s${i}`), ...p.deriveds.map((/** @type {any} */ _, /** @type {number} */ k) => `d${k}`)];

/** The steps of the script. @param {any} p @returns {string[]} */
const stepLines = (p) =>
	p.asyncs.flatMap((/** @type {any} */ a, /** @type {number} */ j) => {
		if (!a.script) return [];
		const e = `await q(${j}, ${js(a.expr)})`;
		return [a.await === 'statement' ? `\t${e};` : a.await === 'variable' ? `\tlet a${j} = ${e};` : `\tlet a${j} = $derived(${e});`];
	});

/** The component in boundary 1, with the script steps. @param {any} p */
function child(p) {
	/** @param {any[]} nodes @returns {any} */
	const find = (nodes) => {
		for (const n of nodes) {
			if (n.boundary === 1) return n;
			const m = n.children && find(n.children);
			if (m) return m;
		}
	};
	return ['<script>', `\tlet { ${childProps(p).join(', ')} } = $props();`, '', ...stepLines(p), '</script>', '', boundaryContent(p, find(p.template)), ''].join('\n');
}

/** @param {any} p @param {string} name */
function component(p, name) {
	const lines = ['<script>'];
	if (p.child) lines.push("\timport Child from './Child.svelte';", '');
	p.sources.forEach((/** @type {number} */ v, /** @type {number} */ i) => lines.push(`\tlet s${i} = $state(${v});`));
	p.deriveds.forEach((/** @type {Expr} */ e, /** @type {number} */ k) => lines.push(`\tlet d${k} = $derived(${js(e)});`));
	lines.push('', '\t// the calls of `q`: `key` is the expression and its request', '\tconst calls = [];', '');
	const kinds = p.asyncs.map((/** @type {any} */ a) => (a.plain ? a.plain : a.thenable ? 'thenable' : 'promise'));
	const mixed = kinds.some((/** @type {string} */ k) => k !== 'promise');
	if (mixed) {
		lines.push(
			'\t// the operand of the `await` of each expression: a promise, a thenable that is not a promise, or a',
			'\t// value that is not a thenable (for every request, or for the even ones)',
			`\tconst kinds = ${JSON.stringify(kinds)};`,
			''
		);
	}
	lines.push('\tfunction q(j, request) {', '\t\tconst call = { key: `${j}:${request}`, settled: false };', '\t\tcalls.push(call);');
	if (mixed) {
		lines.push(
			"\t\tif (kinds[j] === 'all' || (kinds[j] === 'even' && request % 2 === 0)) {",
			'\t\t\tcall.settled = true;',
			'\t\t\treturn 1000 * (j + 1) + request;',
			'\t\t}',
			'\t\tconst promise = new Promise((resolve) => (call.resolve = resolve));',
			"\t\treturn kinds[j] === 'thenable' ? { then: (f, g) => void promise.then(f, g) } : promise;"
		);
	} else lines.push('\t\treturn new Promise((resolve) => (call.resolve = resolve));');
	lines.push(
		'\t}',
		'',
		`\tglobalThis.${name} = {`,
		'\t\tcalls,',
		'\t\tupdate(writes) {',
		'\t\t\tfor (const [i, v] of writes) {',
		...p.sources.map((/** @type {any} */ _, /** @type {number} */ i) => `\t\t\t\t${i ? 'else ' : ''}if (i === ${i}) s${i} = v;`),
		'\t\t\t}',
		'\t\t},',
		'\t\tresolve(key, value) {',
		'\t\t\tconst found = calls.filter((c) => c.key === key && !c.settled);',
		'\t\t\tfor (const c of found) {',
		'\t\t\t\tc.settled = true;',
		'\t\t\t\tc.resolve(value);',
		'\t\t\t}',
		'\t\t\treturn found.length;',
		'\t\t}',
		'\t};',
		''
	);
	if (!p.child) lines.push(...stepLines(p));
	lines.push('</script>', '', markup(p, p.template), '');
	return lines.join('\n');
}

// ---- the expectations ---------------------------------------------------------------------------

/** The HTML of the DOM tokens of the model (`null`: nothing is shown). @param {string[] | null} dom */
function html(dom) {
	if (dom === null) return '';
	/** @type {string[]} */
	const stack = [];
	let s = '';
	for (const t of dom) {
		if (t.startsWith('v:')) s += t.slice(2);
		else if (t.startsWith('pend:')) s += `<i>p${t.slice(5)}</i>`;
		else if (t.startsWith('<')) {
			stack.push(t.slice(1));
			s += `<${t.slice(1)}>`;
		} else s += `</${stack.pop()}>`;
	}
	return s;
}

/** The boundaries that read `$effect.pending()`, in document order. @param {any[]} nodes @returns {number[]} */
const readers = (nodes) => nodes.flatMap((n) => ('boundary' in n ? [n.boundary, ...readers(n.children)] : 'el' in n ? readers(n.children) : []));

/** What a test compares after an input: the DOM, the counts that are shown, the evaluations started. @param {any} p @param {any} o */
function expectation(p, o) {
	const dom = o.dom ?? [];
	const hidden = (/** @type {number} */ B) => dom.includes(`pend:${B}`) || (B !== 0 && hidden(p.boundaries[B].parent));
	const order = [0, ...readers(p.template)];
	if (order.length !== o.reads.length) throw new Error('the readers of the test are not those of the model');
	return {
		html: html(o.dom),
		counts: o.dom === null ? [] : o.reads.filter((/** @type {any} */ _, /** @type {number} */ k) => !hidden(order[k])),
		starts: o.starts.map((/** @type {any} */ [j, q]) => `${j}:${q}`).sort()
	};
}

/**
 * The number of inputs that are compared. The model evaluates content that does not show yet only in
 * the real world, so nothing is compared after an update before all content shows, or once such
 * content is evaluated while a batch is open; the values of a source that two open batches write, and
 * whether batches overlap through an async value, are implementation-defined (sec-annex-e-async-list); and
 * the dependencies of an evaluation in a batch that differ from those of the committed one are not
 * modelled per view (sec-annex-d-async-ext-not-proved), so a program with a conditional expression is
 * compared only while at most one batch is open. So is a program with an async expression that reads a
 * synchronous derived: whether it is evaluated again in a batch after another batch has evaluated the
 * derived with another value is implementation-defined. An evaluation with the current value of a pending
 * async derived (sec-createasyncexpression) becomes the run of its batch when that derived settles
 * with the same value, and its outcome is read by other expressions in the view of its batch; the
 * model evaluates again in the first case (`curAgain`) and does not record the outcome in the second
 * (`curValue`), so nothing is compared from there on.
 * @param {any} p @param {any} res
 */
function cutAt(p, res) {
	let prev = res.mount;
	const conditional = JSON.stringify(p).includes('"ite"') || JSON.stringify(p.asyncs).includes('"der"');
	for (const [n, o] of res.steps.entries()) {
		if ('update' in p.inputs[n] && prev.batches > 0 && (conditional || p.inputs[n].update.some((/** @type {number[]} */ w) => prev.written.includes(w[0])))) return n;
		if (o.curAgain || o.curValue) return n;
		if ('update' in p.inputs[n] && (prev.held || prev.dom === null)) return n;
		if (o.heldBatch || o.unmerged || o.asyncOverlap || o.depsDiffer || o.sharedSource) return n;
		prev = o;
	}
	return res.steps.length;
}

const FAMILIES = [
	{
		name: 'value',
		spec: ['async.expr.value', 'async.expr.update', 'async.derived.value'],
		description:
			'the value of an async expression is the fulfillment value of its promise or thenable, and the operand itself if it is not a thenable; after a change, the new value shows when the batch is committed',
		options: (/** @type {() => number} */ r) => ({ steps: Math.floor(r() * 3), boundaries: Math.floor(r() * 2), operands: true }),
		keep: (/** @type {any} */ p, /** @type {any[]} */ steps) =>
			steps.filter((s) => s.action.update).length >= 1 && p.asyncs.some((/** @type {any} */ a) => a.plain) && p.asyncs.some((/** @type {any} */ a) => a.thenable)
	},
	{
		name: 'script',
		spec: ['async.script.sequential', 'async.derived.value', 'async.batch.commit'],
		description:
			'the steps of a script are evaluated one after the other: an async derived is evaluated for the first time after every earlier async derived and top-level await has settled',
		options: (/** @type {() => number} */ r) => ({ steps: 2 + Math.floor(r() * 3), boundaries: 0, operands: r() < 0.3, plainSteps: true }),
		keep: (/** @type {any} */ p, /** @type {any[]} */ steps) => {
			// a plain await before an async derived, and an update after the script has ended
			const plain = p.asyncs.findIndex((/** @type {any} */ a) => a.await);
			return (
				plain >= 0 &&
				p.asyncs.some((/** @type {any} */ a, /** @type {number} */ j) => j > plain && a.script && !a.await) &&
				steps.length >= p.asyncs.filter((/** @type {any} */ a) => a.script && a.plain !== 'all').length &&
				steps.some((s) => s.action.update)
			);
		}
	},
	{
		name: 'independent',
		spec: ['async.derived.independent', 'async.expr.update'],
		description:
			'a change that affects several async deriveds, which were created one after the other, evaluates all of them at once',
		options: (/** @type {() => number} */ r) => ({ steps: 2 + Math.floor(r() * 3), boundaries: 0, own: true }),
		keep: (/** @type {any} */ p, /** @type {any[]} */ steps) =>
			steps.some((s) => s.action.update && s.starts.filter((/** @type {string} */ k) => p.asyncs[Number(k.split(':')[0])].script).length >= 2)
	},
	{
		name: 'equal',
		spec: ['async.derived.equal', 'async.expr.update'],
		description:
			'an evaluation of an async derived that resolves to the value that the derived has does not evaluate the expressions that depend only on the derived again',
		options: (/** @type {() => number} */ r) => ({ steps: 1 + Math.floor(r() * 2), boundaries: 0, mod: true, own: true }),
		// an update after which an async derived settles with the value that it had
		keep: (/** @type {any} */ p, /** @type {any[]} */ steps) => {
			/** @type {Map<string, number>} */
			const last = new Map();
			let updated = false;
			for (const s of steps) {
				if (s.action.update) updated = true;
				else {
					const j = s.action.resolve[0].split(':')[0];
					if (updated && p.asyncs[j].script && last.get(j) === s.action.resolve[1]) {
						const readers = p.asyncs.filter((/** @type {any} */ a) => !a.script && readsOnly(a.expr, Number(j)));
						if (readers.length > 0) return true;
					}
					last.set(j, s.action.resolve[1]);
				}
			}
			return false;
		}
	},
	{
		name: 'pending',
		spec: ['async.effect-pending.count', 'async.effect-pending.root'],
		description:
			'$effect.pending() is the number of pending evaluations whose nearest boundary, with or without a pending snippet, is that of the reader; content outside every boundary belongs to the root boundary',
		options: (/** @type {() => number} */ r) => ({ steps: Math.floor(r() * 2), boundaries: 1 + Math.floor(r() * 3) }),
		keep: (/** @type {any} */ p, /** @type {any[]} */ steps) =>
			new Set(steps.flatMap((s) => (s.counts.length === p.boundaries.length ? s.counts.flatMap((/** @type {number} */ c, /** @type {number} */ k) => (c > 0 ? [k] : [])) : []))).size >= 2 &&
			steps.some((s) => s.counts[0] > 0)
	},
	{
		name: 'component',
		spec: ['async.effect-pending.count', 'async.effect-pending.root', 'async.derived.independent'],
		description:
			'a pending evaluation of an async derived of a component inside a svelte:boundary counts for $effect.pending() in that boundary, and not outside it',
		options: (/** @type {() => number} */ r) => ({ steps: 1 + Math.floor(r() * 2), boundaries: 1 + Math.floor(r() * 2), child: true }),
		// an update that evaluates an async derived of the component again
		keep: (/** @type {any} */ p, /** @type {any[]} */ steps) =>
			steps.some((s) => s.action.update && s.counts[1] > 0 && s.starts.some((/** @type {string} */ k) => p.asyncs[Number(k.split(':')[0])].script))
	}
];

/** The expression reads async derived `k` and no other signal. @param {Expr} e @param {number} k @returns {boolean} */
function readsOnly(e, k) {
	if ('asy' in e) return e.asy === k;
	if ('add' in e) return e.add.every((/** @type {Expr} */ x) => 'lit' in x || readsOnly(x, k));
	return false;
}

/** @param {any} f @param {any} mount @param {any[]} steps @param {string} name */
function test(f, mount, steps, name) {
	const rows = steps.map((s) => `\t${JSON.stringify(s)}`).join(',\n');
	return `// Generated by tools/lean-packages/08-async-02.js from the Lean model of asynchronous reactivity
// (formal/lean/SvelteAsync/Pkg08Async02*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * After the mount and after each input: the DOM, \`$effect.pending()\` where it shows, in document
 * order, and the evaluations that the input started (the expression and its request).
 */
const mount = ${JSON.stringify(mount)};
const steps = [
${rows}
];

export default defineTest({
	spec: ${JSON.stringify(f.spec)},
	description: ${JSON.stringify(`${f.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		let seen = 0;
		const check = async (label, expected) => {
			for (let k = 0; k < 8; k++) await tick();
			const copy = target.cloneNode(true);
			const counts = [...copy.querySelectorAll('i.c')].map((x) => Number(x.textContent));
			for (const x of copy.querySelectorAll('i.c')) x.remove();
			const starts = api.calls.slice(seen).map((c) => c.key).sort();
			seen = api.calls.length;
			assert.deepEqual(starts, expected.starts, label + ': evaluations started');
			assert.htmlEqual(copy.innerHTML, expected.html, label + ': DOM');
			assert.deepEqual(counts, expected.counts, label + ': $effect.pending()');
		};
		await check('mount', mount);
		for (const [n, step] of steps.entries()) {
			if (step.action.update) api.update(step.action.update);
			else assert.equal(api.resolve(...step.action.resolve), step.settled, 'step ' + n + ': pending evaluations');
			await check('step ' + n + ': ' + JSON.stringify(step.action), step);
		}
	}
});
`;
}

// ---- generation ---------------------------------------------------------------------------------

/** @param {any[]} programs @returns {any[]} */
function runModel(programs) {
	const res = JSON.parse(execFileSync(BIN, ['pkg-08-async-02'], { input: JSON.stringify(programs), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (res.error) throw new Error(res.error);
	return res;
}

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, any>} */
const stats = {};
for (const [k, f] of FAMILIES.entries()) {
	const r = rng(8200 + k);
	const programs = Array.from({ length: 400 }, () => program(r, f.options(r)));
	const results = runModel(programs);
	let n = 0;
	for (const [i, p] of programs.entries()) {
		if (n === PER_FAMILY) break;
		const res = results[i];
		const mount = expectation(p, res.mount);
		let prev = res.mount;
		const steps = res.steps.slice(0, cutAt(p, res)).flatMap((/** @type {any} */ o, /** @type {number} */ m) => {
			const input = p.inputs[m];
			if (!('update' in input) && !o.resolved) return [];
			const settled = o.resolved ? prev.pending.filter((/** @type {any} */ [j, q]) => j === o.resolved[0] && q === o.resolved[1]).length : 0;
			const action = 'update' in input ? { update: input.update } : { resolve: [`${o.resolved[0]}:${o.resolved[1]}`, o.resolved[2]] };
			prev = o;
			return [{ action, ...(o.resolved ? { settled } : {}), ...expectation(p, o) }];
		});
		if (!f.keep(p, steps)) continue;
		const name = `${f.name}-${String(n++).padStart(2, '0')}`;
		const api = `__formal_pkg_08_async_02_${name.replace('-', '_')}`;
		files.set(`${name}/main.svelte`, component(p, api));
		if (p.child) files.set(`${name}/Child.svelte`, child(p));
		files.set(`${name}/test.js`, test(f, mount, steps, api));
	}
	if (n < PER_FAMILY) throw new Error(`${f.name}: only ${n} programs`);
	stats[f.name] = n;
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
	console.log(`${KEY}: ${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify(stats));
}
