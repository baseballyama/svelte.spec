#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-render-rows-09-13-21 from the Lean model
// of removable units (formal/lean/SvelteRender/MotionUnits.lean) with animation frames at their
// clock times (`frameF`, formal/lean/SvelteRender/Rows091321Frame.lean), for the theorems
// `kreach_doc`, `kreach_proj`, `kreach_render` and `kreach_update` (formal/lean/SvelteRender/
// Rows091321Doc.lean and Rows091321DocRender.lean, Annex D.6, spec/93-annex-d-formal/06-render.md,
// sec-annex-d-render-rows-091321-doc).
//
//   node tools/gen-lean-render-rows-09-13-21-tests.js [--seed 1] [--count 16] [--model "<command>"]
//        [--out dir] [--check]
//
// The theorems say that on every reachable state the shown content (the elements that are not in a
// unit being removed, the items of each blocks in list order) is the content that the template
// selects for the current values, whatever the history of the updates, the outros, their
// reversals and the frames. Each scenario is a random template of nested `#if`, `#key`, keyed
// `#each` (whose body is made of elements only, `DocT`) and `<svelte:element>` blocks, and a random
// sequence of updates of their variables (lists without duplicate keys, `KReach`) and of animation
// frames every 16 ms, so that units are removed, selected again while they are being removed and
// updated while they are being removed. The variable of a block inside a unit being removed may be
// written: the theorem covers the update of the content of a unit that is selected again
// (reactivity.effect.resume).
//
// The observations after the mount and after each step are:
// * the shown elements: the list, in document order, of the labels of the elements of the output
//   that are not inert and have no inert ancestor. The top element of every unit has an outro or
//   no transition below it, and transitions are local, so the elements of a unit being removed are
//   exactly those below an inert element (transition.outro.inert). The expected list is `denL` of
//   the current values (the selected content). Its order is the order of `denL`, computed by this
//   generator (`selected`): the machine does not keep the order of the DOM nodes (`projL` imposes
//   the list order, sec-annex-d-render-rows-091321-doc-simplifications), so each.keyed.order is
//   checked against the definition of the selected content, not against the model. The generator
//   checks on the output of the model that the shown elements of every state are those, as a
//   multiset (`kreach_proj`), and fails otherwise.
// * the elements in the document, shown or being removed, with their local names, as the model
//   `motion-frames` gives them (`present`; transition.outro.wait: the nodes of a unit being removed
//   stay until its outros have finished; svelte-element.create: the tag name).
// * the identity of the DOM nodes: the model `motion-frames-ids` gives the instance number of every
//   element in the document; a test records the DOM node of each instance number and checks that
//   the same instance is the same node in later steps (each.keyed.reuse, transition.outro.resume)
//   and that a new instance is a node that was never seen before (key.change,
//   svelte-element.tag-change).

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
const count = Number(opt('count', '16'));
const model = opt('model', path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' motion-frames');
const idsModel = opt('ids-model', path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' motion-frames-ids');
const check = args.includes('--check');
const outDir = opt('out', path.join(root, 'tests/suite/90-formal-render-rows-09-13-21'));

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

function runModel(input, cmd = model) {
	const out = execSync(cmd, { input: JSON.stringify(input), encoding: 'utf8', shell: '/bin/sh', cwd: root });
	return JSON.parse(out);
}

/* ------------------------------------------------------------------ scenarios */

function builder() {
	const b = { vars: [], cfgs: [], fns: [], nextEl: 1, nextBlk: 0, env: [] };
	b.newVar = (kind, init) => {
		const v = b.vars.length;
		b.vars.push({ kind });
		b.env.push([v, init]);
		return v;
	};
	return b;
}

/** A transition function with one configuration (linear easing, integer times). */
function fnWith(b, rng, durs) {
	b.cfgs.push({ delay: rng.pick([0, 0, 0, 20]), duration: rng.pick(durs), easing: 'linear', css: true, tick: false });
	b.fns.push({ throws: false, deferred: false, cfgs: [b.cfgs.length - 1] });
	return b.fns.length - 1;
}

/** Directive kinds of the top element of a unit: an outro, or no outro at all. All are local, so
 *  the elements below the top element play no outro when the unit is removed. */
const TOP_KINDS = [['transition'], ['transition'], ['out'], ['in', 'out'], ['in'], []];
/** Directive kinds of the other elements: no outro. */
const INNER_KINDS = [[], [], ['in']];

function dirsOf(rng, b, kinds) {
	return kinds.map((k) => {
		const fnVar = b.newVar('fn', [fnWith(b, rng, [40, 60, 100, 140])]);
		return { kind: k, in: k !== 'out', out: k !== 'in', global: false, fn: fnVar };
	});
}

function newValue(rng, kind, cur) {
	switch (kind) {
		case 'bool':
			return cur.length ? [] : [1];
		case 'list':
			return rng.shuffle([1, 2, 3, 4]).slice(0, rng.int(0, 4));
		case 'tag':
			return rng.chance(0.3) ? [] : [rng.int(1, 3)];
		default:
			return [rng.int(0, 2)];
	}
}

function genDoc(rng) {
	const b = builder();
	/** An element: `top` when it is the first node of the content of a unit; `blocks`: whether
	 *  blocks may be nested in it; `hid`: whether the elements of its fragment are hidden by an
	 *  inert element when the unit is removed (the top element of the unit has an outro). The outro
	 *  of a `<svelte:element>` plays when the unit whose fragment holds it is removed, so it has an
	 *  outro only when `hid` holds. */
	const mkEl = (depth, top, blocks, hid) => {
		const kinds = rng.pick(top ? TOP_KINDS : INNER_KINDS);
		const n = { el: b.nextEl++, dirs: dirsOf(rng, b, kinds), kids: [] };
		const h = top ? kinds.includes('out') || kinds.includes('transition') : hid;
		if (blocks && depth < 3 && rng.chance(0.55)) n.kids.push(mkBlock(depth + 1, h));
		if (!blocks && depth < 3 && rng.chance(0.3)) n.kids.push(mkEl(depth + 1, false, false, h));
		if (blocks && depth < 3 && rng.chance(0.25)) n.kids.push(mkEl(depth + 1, false, true, h));
		return n;
	};
	const mkBlock = (depth, hid) => {
		const id = b.nextBlk++;
		const kind = rng.pick(['if', 'if', 'if', 'each', 'each', 'key', 'dyn']);
		if (kind === 'if') return { if: id, var: b.newVar('bool', rng.chance(0.6) ? [1] : []), kids: [mkEl(depth, true, true)] };
		if (kind === 'each') {
			// the body of an each block is made of elements only (`DocT`)
			const keys = rng.shuffle([1, 2, 3, 4]).slice(0, rng.int(1, 3));
			return { each: id, var: b.newVar('list', keys), body: [mkEl(depth, true, false)] };
		}
		if (kind === 'key') return { key: id, var: b.newVar('num', [rng.int(0, 2)]), kids: [mkEl(depth, true, true)] };
		const kinds = rng.pick(hid ? TOP_KINDS : INNER_KINDS);
		const n = { dyn: id, var: b.newVar('tag', [rng.int(1, 3)]), dirs: dirsOf(rng, b, kinds), kids: [] };
		n.el = b.nextEl++;
		if (depth < 3 && rng.chance(0.5)) n.kids.push(mkBlock(depth + 1, hid || kinds.includes('out') || kinds.includes('transition')));
		return n;
	};
	const prog = [mkBlock(0, true)];
	if (rng.chance(0.5)) prog.push(mkBlock(0, true));
	if (rng.chance(0.3)) prog.unshift(mkEl(1, false, false, true));
	const blockVars = [];
	// pairs of the variable of an `#if` block and of a block nested in its content
	const nested = [];
	const walk = (ns, ifs) => {
		for (const n of ns) {
			const isBlock = n.if !== undefined || n.each !== undefined || n.key !== undefined || n.dyn !== undefined;
			if (isBlock) {
				blockVars.push(n.var);
				for (const o of ifs) nested.push([o, n.var]);
			}
			walk(n.kids ?? n.body ?? [], n.if !== undefined ? [...ifs, n.var] : ifs);
		}
	};
	walk(prog, []);
	const cur = new Map(b.env);
	let t = 304;
	const steps = [{ frame: t }];
	const set = (v, val) => {
		cur.set(v, val);
		steps.push({ set: [[v, val]] });
	};
	const n = rng.int(4, 9);
	for (let i = 0; i < n; i++) {
		if (nested.length && rng.chance(0.3)) {
			// the content of an `#if` block is removed, a block inside it is updated while it is being
			// removed, and it is selected again (transition.outro.resume, reactivity.effect.resume)
			const [o, v] = rng.pick(nested);
			if (!(cur.get(o) ?? []).length) set(o, [1]);
			for (let j = rng.int(0, 1); j > 0; j--) steps.push({ frame: (t += 16) });
			set(o, []);
			if (rng.chance(0.5)) steps.push({ frame: (t += 16) });
			set(v, newValue(rng, b.vars[v].kind, cur.get(v) ?? []));
			set(o, [1]);
		} else {
			const v = rng.pick(blockVars);
			set(v, newValue(rng, b.vars[v].kind, cur.get(v) ?? []));
		}
		const k = rng.pick([0, 0, 1, 1, 2, 3]);
		for (let j = 0; j < k; j++) steps.push({ frame: (t += 16) });
	}
	for (let j = 0; j < 12; j++) steps.push({ frame: (t += 16) });
	return { prog, cfgs: b.cfgs, fns: b.fns, env: b.env, vars: b.vars, steps };
}

/* ------------------------------------------------------------------ the selected content */

/** `denL` of Rows091321DocRender.lean as the labels of the generated component, in document
 *  order: an element `e<id>` followed by one `-<key>` per enclosing each item, `#key` block and
 *  `<svelte:element>`. */
function selected(sc, env) {
	const acc = [];
	const val = (v) => env.get(v) ?? [];
	const walk = (ns, label) => {
		for (const n of ns) {
			if (n.if !== undefined) {
				if (val(n.var).length) walk(n.kids, label);
			} else if (n.each !== undefined) {
				for (const k of val(n.var)) walk(n.body, label + '-' + k);
			} else if (n.key !== undefined) walk(n.kids, label + '-' + (val(n.var)[0] ?? 0));
			else if (n.dyn !== undefined) {
				if (val(n.var).length) {
					const lab = label + '-' + val(n.var)[0];
					acc.push(`e${n.el}${lab}`);
					walk(n.kids, lab);
				}
			} else {
				acc.push(`e${n.el}${label}`);
				walk(n.kids, label);
			}
		}
	};
	walk(sc.prog, '');
	return acc;
}

/** The element ids above each element id in the template. */
function ancestors(sc) {
	const m = new Map();
	const walk = (ns, up) => {
		for (const n of ns) {
			if (n.el !== undefined) m.set(n.el, up);
			walk(n.kids ?? n.body ?? [], n.el !== undefined ? [...up, n.el] : up);
		}
	};
	walk(sc.prog, []);
	return m;
}

const idOf = (label) => Number(label.slice(1).split('-')[0]);
const segsOf = (label) => label.split('-').slice(1);

/** The elements of a state of the model that are shown: present, not inert and below no inert
 *  element. */
function modelShown(sc, op) {
	const anc = ancestors(sc);
	const under = (i, l) => {
		const si = segsOf(i);
		const sl = segsOf(l);
		if (idOf(i) === idOf(l)) return si.join('-') === sl.join('-');
		return (anc.get(idOf(l)) ?? []).includes(idOf(i)) && si.every((s, k) => sl[k] === s);
	};
	return op.present.filter((l) => !op.inert.some((i) => under(i, l)));
}

/* ------------------------------------------------------------------ component */

const TAGS = ['div', 'section', 'article'];

/** The local name of the element of a label: `p` or `div` for an element of the template (see
 *  `component`), the tag of the value (the last key of the label) for a `<svelte:element>`. */
function localNames(sc) {
	const m = new Map();
	const walk = (ns) => {
		for (const n of ns) {
			if (n.dyn !== undefined) m.set(n.el, 'dyn');
			else if (n.el !== undefined) m.set(n.el, n.kids.length === 0 ? 'p' : 'div');
			walk(n.kids ?? n.body ?? []);
		}
	};
	walk(sc.prog);
	return (label) => {
		const k = m.get(idOf(label));
		if (k !== 'dyn') return k;
		const segs = segsOf(label);
		return TAGS[Number(segs[segs.length - 1]) - 1];
	};
}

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
	L.push('');
	L.push('\tinstallInert();');
	L.push('');
	L.push(`\tconst T = ${JSON.stringify(TAGS)};`);
	sc.cfgs.forEach((c, i) => {
		L.push(`\tconst c${i} = () => ({ delay: ${c.delay}, duration: ${c.duration}, css: (/** @type {number} */ t) => \`opacity: \${t}\` });`);
	});
	sc.fns.forEach((f, i) => {
		L.push(`\tconst t${i} = () => c${f.cfgs[0]}();`);
	});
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
	const attrs = (n, idExpr) => [`id="${idExpr}"`, ...(n.dirs ?? []).map((d) => `${d.kind}:v${d.fn}`)].join(' ');
	const emit = (ns, ind, label) => {
		for (const n of ns) {
			if (n.if !== undefined) {
				L.push(`${ind}{#if v${n.var}}`);
				emit(n.kids, ind + '\t', label);
				L.push(`${ind}{/if}`);
			} else if (n.each !== undefined) {
				L.push(`${ind}{#each v${n.var} as k${n.each} (k${n.each})}`);
				emit(n.body, ind + '\t', label + `-{k${n.each}}`);
				L.push(`${ind}{/each}`);
			} else if (n.key !== undefined) {
				L.push(`${ind}{#key v${n.var}}`);
				emit(n.kids, ind + '\t', label + `-{v${n.var}}`);
				L.push(`${ind}{/key}`);
			} else if (n.dyn !== undefined) {
				const lab = label + `-{v${n.var}}`;
				L.push(`${ind}<svelte:element this={v${n.var} === null ? null : T[v${n.var} - 1]} ${attrs(n, `e${n.el}${lab}`)}>`);
				emit(n.kids, ind + '\t', lab);
				L.push(`${ind}</svelte:element>`);
			} else if (n.kids.length === 0) L.push(`${ind}<p ${attrs(n, `e${n.el}${label}`)}>${n.el}</p>`);
			else {
				L.push(`${ind}<div ${attrs(n, `e${n.el}${label}`)}>`);
				emit(n.kids, ind + '\t', label);
				L.push(`${ind}</div>`);
			}
		}
	};
	emit(sc.prog, '\t', '');
	L.push('</output>');
	return L.join('\n') + '\n';
}

function modelInput(sc) {
	const strip = (ns) =>
		ns.map((n) => {
			const o = { ...n };
			if (o.dyn !== undefined) {
				o.dyn = o.el;
				delete o.el;
			}
			if (o.kids) o.kids = strip(o.kids);
			if (o.body) o.body = strip(o.body);
			if (o.dirs) o.dirs = o.dirs.map(({ kind, ...d }) => d);
			return o;
		});
	return { prog: strip(sc.prog), cfgs: sc.cfgs, fns: sc.fns, env: sc.env, intro: true, steps: sc.steps };
}

/* ------------------------------------------------------------------ requirements */

/** The requirements that a test exercises, from what the model computes for it. */
function requirements(sc, out, envs) {
	const reqs = new Set();
	const kinds = new Set();
	const walk = (ns) => {
		for (const n of ns) {
			if (n.if !== undefined) kinds.add('if');
			if (n.each !== undefined) kinds.add('each');
			if (n.key !== undefined) kinds.add('key');
			if (n.dyn !== undefined) kinds.add('dyn');
			walk(n.kids ?? n.body ?? []);
		}
	};
	walk(sc.prog);
	if (kinds.has('if')) reqs.add('if.select');
	if (kinds.has('each')) reqs.add('each.render').add('each.keyed.order');
	if (kinds.has('key')) reqs.add('key.initial');
	if (kinds.has('dyn')) reqs.add('svelte-element.create');
	const ops = out.ops;
	// the tag variables of `<svelte:element>`s with an outro
	const outroVars = new Set();
	const walkD = (ns) => {
		for (const n of ns) {
			if (n.dyn !== undefined && n.dirs.some((d) => d.out)) outroVars.add(n.var);
			walkD(n.kids ?? n.body ?? []);
		}
	};
	walkD(sc.prog);
	const resumedIds = [];
	let frozenWrite = false;
	// the top elements of the bodies of each blocks (the items)
	const itemIds = new Set();
	const walkI = (ns) => {
		for (const n of ns) {
			if (n.each !== undefined) for (const m of n.body) itemIds.add(m.el);
			walkI(n.kids ?? n.body ?? []);
		}
	};
	walkI(sc.prog);
	for (let i = 1; i < ops.length; i++) {
		const op = ops[i];
		if (op.inert.length) reqs.add('transition.outro.inert').add('transition.outro.wait');
		if (!op.set) continue;
		const before = envs[i - 1];
		const after = envs[i];
		for (const [v] of op.set) {
			if (ops[i - 1].frozen.includes(v)) frozenWrite = true;
			const kind = sc.vars[v].kind;
			const b = before.get(v) ?? [];
			const a = after.get(v) ?? [];
			if (kind === 'list' && a.some((k) => b.includes(k))) reqs.add('each.keyed.reuse');
			if (kind === 'num' && (a[0] ?? 0) !== (b[0] ?? 0)) reqs.add('key.change');
			if (kind === 'tag' && a.length === 0) reqs.add('svelte-element.falsy');
			if (kind === 'tag' && a.length && b.length && a[0] !== b[0]) {
				reqs.add('svelte-element.tag-change');
				if (outroVars.has(v)) reqs.add('transition.svelte-element.replace');
			}
		}
		// a unit being removed is selected again: an element inert before the update is shown after it
		const shownAfter = modelShown(sc, op);
		const back = ops[i - 1].inert.filter((l) => shownAfter.includes(l));
		if (back.length) {
			reqs.add('transition.outro.resume');
			resumedIds.push(...back.map(idOf));
			if (frozenWrite) reqs.add('reactivity.effect.resume');
		}
	}
	if (resumedIds.some((id) => itemIds.has(id))) reqs.add('transition.outro.each-group-resume');
	return [...reqs].sort();
}

/* ------------------------------------------------------------------ test file */

function testFile(sc, exp, reqs, label) {
	return `// Generated by tools/gen-lean-render-rows-09-13-21-tests.js from the Lean model of removable units
// with frames at their clock times (formal/lean/SvelteRender/MotionUnits.lean and Rows091321Frame.lean;
// theorems kreach_doc, kreach_proj, kreach_render and kreach_update in Rows091321Doc.lean and
// Rows091321DocRender.lean, Annex D.6, sec-annex-d-render-rows-091321-doc). Do not edit: regenerate.
import { defineTest } from '#harness';
import { uninstallInert } from './inert.js';

/** \`mount\`: the observation after the mount; \`ops\`: the scenario (a flush by button \`set\`, or
 *  an animation frame at clock time \`tick\`) with the observation after each step. \`shown\`: the
 *  elements that are not inert and have no inert ancestor, in document order: the content that the
 *  template selects for the current values, in the order of the definition of the selected content
 *  (\`denL\`, computed by the generator; the model does not keep the order of DOM nodes).
 *  \`present\`: every element in the document, shown or being removed, as the model gives it, with
 *  its local name and its instance number (a number is the same DOM node in every step that lists
 *  it, and a new number is a new DOM node). */
const expected = ${JSON.stringify(exp)};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: 'After any sequence of updates and animation frames, while units are being removed, selected again and updated, the elements that are not being removed are, in document order, the content that the template selects for the current values, the units being removed stay in the document until their outros end, and kept units keep their DOM nodes (generated from the Lean model, seed ${label})',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, raf }) {
		try {
			const buttons = target.querySelectorAll('button');
			const [output] = target.querySelectorAll('output');
			const shown = () =>
				[...output.querySelectorAll('[id^="e"]')].filter((e) => e.closest('[inert]') === null).map((e) => e.id);
			/** @type {Map<number, Element>} */
			const nodes = new Map();
			/** @type {Set<Element>} */
			const seen = new Set();
			/** @param {{ shown: string[], present: [string, string, number][] }} exp @param {string} where */
			const observe = (exp, where) => {
				assert.deepEqual(shown(), exp.shown, where + ': shown elements');
				const all = [...output.querySelectorAll('[id^="e"]')];
				assert.deepEqual(all.map((e) => e.id).sort(), exp.present.map((p) => p[0]).sort(), where + ': elements in the document');
				for (const [label, name, n] of exp.present) {
					const el = /** @type {Element} */ (all.find((e) => e.id === label));
					assert.equal(el.localName, name, where + ': local name of ' + label);
					if (nodes.has(n)) assert.ok(nodes.get(n) === el, where + ': ' + label + ' is the same DOM node as before');
					else {
						assert.ok(!seen.has(el), where + ': ' + label + ' is a new DOM node');
						nodes.set(n, el);
						seen.add(el);
					}
				}
			};
			observe(expected.mount, 'mount');
			for (let i = 0; i < expected.ops.length; i++) {
				const op = expected.ops[i];
				if (op.set !== undefined) {
					buttons[op.set].click();
					flushSync();
				} else raf.tick(op.tick);
				observe(op, 'step ' + i + ' (' + JSON.stringify(op.set !== undefined ? { set: op.set } : { tick: op.tick }) + ')');
			}
		} finally {
			uninstallInert();
		}
	}
});
`;
}

/* ------------------------------------------------------------------ main */

const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const files = new Map();
const inert = fs.readFileSync(path.join(root, 'tests/suite/90-formal-render-motion/motion-000/inert.js'), 'utf8');
const rng = rngOf(seed * 7919 + 91321);
const stats = {};
let made = 0;
let tries = 0;
while (made < count && tries < count * 40) {
	tries++;
	const sc = genDoc(rng);
	const out = runModel(modelInput(sc));
	if (out.error) {
		stats['error ' + out.error] = (stats['error ' + out.error] ?? 0) + 1;
		continue;
	}
	// the values after the mount and after each step
	const envs = [];
	let env = new Map(sc.env);
	envs.push(env);
	for (const st of sc.steps) {
		if (st.set) {
			env = new Map(env);
			for (const [v, val] of st.set) env.set(v, val);
		}
		envs.push(env);
	}
	if (out.ops.length !== envs.length) throw new Error(`unexpected number of observations: ${out.ops.length} for ${envs.length}`);
	// the conclusion of `kreach_proj`: on every state the shown elements of the model are the
	// selected content of the current values
	for (let i = 0; i < out.ops.length; i++) {
		if (out.ops[i].failed) throw new Error('unexpected failed boundary');
		const want = selected(sc, envs[i]);
		const got = modelShown(sc, out.ops[i]);
		if (!same([...got].sort(), [...want].sort()))
			throw new Error(`model contradicts kreach_proj at step ${i}: ${JSON.stringify(got)}, expected ${JSON.stringify(want)}\n${JSON.stringify(modelInput(sc))}`);
	}
	const ids = runModel(modelInput(sc), idsModel);
	if (ids.ops.length !== out.ops.length) throw new Error('unexpected number of observations of motion-frames-ids');
	for (let i = 0; i < out.ops.length; i++) {
		const a = ids.ops[i].ids.map((p) => p[0]).sort();
		if (!same(a, [...out.ops[i].present].sort())) throw new Error(`motion-frames-ids differs from motion-frames at step ${i}`);
		if (new Set(a).size !== a.length) throw new Error(`two elements with the same label at step ${i}`);
	}
	if (!out.ops.some((op) => op.inert.length)) {
		stats['no unit being removed'] = (stats['no unit being removed'] ?? 0) + 1;
		continue;
	}
	let k = 0;
	const ops = [];
	const nameOf = localNames(sc);
	const presentAt = (i) => ids.ops[i].ids.map(([l, n]) => [l, nameOf(l), n]).sort((a, b) => (a[0] < b[0] ? -1 : 1));
	for (let i = 1; i < out.ops.length; i++) {
		const st = sc.steps[i - 1];
		const shown = selected(sc, envs[i]);
		const present = presentAt(i);
		ops.push(st.set ? { set: k++, shown, present } : { tick: st.frame, shown, present });
	}
	const exp = { mount: { shown: selected(sc, envs[0]), present: presentAt(0) }, ops };
	const name = `doc-${String(made).padStart(3, '0')}`;
	files.set(`${name}/main.svelte`, component(sc));
	files.set(`${name}/test.js`, testFile(sc, exp, requirements(sc, out, envs), `${seed}/doc/${made}`));
	files.set(`${name}/inert.js`, inert);
	made++;
}
if (made < count) console.error(`only ${made} of ${count} scenarios after ${tries} tries`);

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
