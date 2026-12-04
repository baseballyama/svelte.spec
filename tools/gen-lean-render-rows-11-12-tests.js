#!/usr/bin/env node
// Generates conformance tests from the Lean models of the remaining parts of rows 11 and 12 of the
// coverage table of Annex D (formal/lean/SvelteRender/Rows1112All*.lean,
// spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-all).
//
//   node tools/gen-lean-render-rows-11-12-tests.js [--count 8] [--seed 1] [--out DIR]
//
// Families, each test checking only observable behavior:
//
// * `log-NNN`: one component whose elements have delegated `onclick` attributes, `onclickcapture`
//   attributes, listeners added by an attachment with `addEventListener` and with `on` of
//   `svelte/events` (in both phases), one of them possibly a disabled button; listeners added on
//   the mount target after `mount`; `onclick` on `svelte:body`, `svelte:document` and
//   `svelte:window`; handlers that call `stopPropagation()` or `stopImmediatePropagation()`. A
//   click on the innermost element: the handlers called, in order, as the extended dispatch
//   `xDispatch` computes them; the generator checks in Lean that the path satisfies
//   `NoGlobalSkip` (`noGlobalSkipB`), and that the calls are the log that the requirements call
//   for (`rlog`, `full_log_nostop`) when no handler stops, and `rlog` up to the first handler
//   that stops followed only by calls made by listeners of its node in its phase otherwise
//   (`full_log_imm`, SvelteRender/Rows1112AllLog.lean). Each test cites the requirements whose
//   situation it contains (a disabled element with a delegated handler, a native listener that
//   stops, and so on). Paths on which a native or managed listener stops
//   propagation before a bubble-phase managed listener of its node are not generated
//   (`native_stop_example`: the reference implementation and the algorithms of the specification
//   depart from event.delegate.managed-boundary there).
// * `fwd-NNN`: a component that spreads its rest props onto an element, with attributes before
//   and after the spread; the parent passes `on`-prefixed props, changes them with a button, and
//   clicks the element: the functions called are those that `forward_handler`,
//   `spread_handler_reach` and `spread_dispatch` (SvelteRender/Rows1112AllForward.lean) give: the
//   value of the key in the last merged object (the last attribute or spread property of that
//   name), and only it, none when there is none. Expected values computed here from these
//   conclusions.
// * `group-NNN`, `radio-NNN`, `select-NNN`, `multi-NNN`, `content-NNN`: a checkbox group, a radio
//   group, a single `select`, a `select multiple` and a `bind:textContent` element; assignments of
//   the bound value by buttons and changes by the user (the property set, then the event), each
//   followed by `flushSync()`: the element after each flush is what `group_shows_after_flush`,
//   `radio_shows_after_flush`, `select_shows_after_flush`, `multi_shows_after_flush` and
//   `content_shows_after_flush` (SvelteRender/Rows1112AllBind.lean) give for the bound value;
//   for a `select multiple` with a bound value that is not an Array, the selection as it was
//   (`multi_keeps_invalid`). The bound value after a change by the user is the value that the
//   listener of the model assigns (`checkboxGroup.read`, `radioRead`, `selRead`, the property),
//   which is the definition of the listener (step 3 of sec-bindgroup, ReadSelection of
//   sec-bindselectvalue, sec-bindcontent), not a theorem. Expected values computed here.
// * `select-setup-NNN`, `multi-setup-NNN`: a single `select` and a `select multiple` whose bound
//   value is `undefined` when the binding is set up, with options that have the `selected`
//   attribute: the bound value and the selection after the setup are what `select_setup_selected`
//   and `multi_setup_keeps` give (the option value of the selected option, an Array of those of
//   the selected options or nothing when none is selected, the selection left as it is), then the
//   steps of `select-NNN` and `multi-NNN`.
//
// The dispatch model (`log-NNN`) runs through `lake env lean` on a generated file of `#eval`
// commands (formal/lean must be built: `lake build SvelteRender`).

import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const lean = path.join(root, 'formal/lean');

const args = process.argv.slice(2);
const opt = (name, def) => {
	const i = args.indexOf(`--${name}`);
	return i >= 0 ? args[i + 1] : def;
};
const count = Number(opt('count', 8));
const seed = Number(opt('seed', 1));
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-render-rows-11-12')));

function rng(a) {
	return () => {
		a |= 0;
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

function hash(s) {
	let h = 2166136261;
	for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619);
	return h >>> 0;
}

const HEADER =
	'// Generated by tools/gen-lean-render-rows-11-12-tests.js from the Lean models of bindings and\n' +
	'// events (formal/lean/SvelteRender/Rows1112All*.lean, Annex D.6). Do not edit: regenerate.\n';

const pad = (i) => String(i).padStart(3, '0');
const leanList = (xs) => `[${xs.join(', ')}]`;

/** Runs the `#eval` lines in Lean and returns the printed lines, parsed as JSON. */
function runLean(evals) {
	const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'lean-rows-11-12-'));
	const file = path.join(tmp, 'Run.lean');
	const src = [
		'import SvelteRender.Rows1112AllLog',
		'open SvelteRender SvelteRender.BindEvents SvelteRender.BindEventsExt SvelteRender.Rows1112All',
		'def sp (hs : List Nat) (g : Bool) (extra : List (Lis Nat)) : DNode Nat :=',
		'  ⟨hs.map (fun h => Lis.managed "click" false h) ++ extra, [], false, g⟩',
		...evals
	].join('\n');
	fs.writeFileSync(file, src + '\n');
	try {
		const text = execFileSync('lake', ['env', 'lean', file], { cwd: lean, maxBuffer: 1 << 26 }).toString();
		const lines = text.split('\n').filter((l) => l.startsWith('['));
		if (lines.length !== evals.length) throw new Error(`model output: ${text}`);
		return lines.map((l) => JSON.parse(l));
	} finally {
		fs.rmSync(tmp, { recursive: true, force: true });
	}
}

/* --------------------------------------------------------------------------------- log */

function genLog(r) {
	const int = (n) => Math.floor(r() * n);
	let id = 1;
	const mode = () => {
		const x = r();
		return x < 0.7 ? 0 : x < 0.85 ? 1 : 2;
	};
	const h = () => ({ id: id++, mode: mode() });
	const m = 1 + int(3);
	const disabledAt = m > 1 && r() < 0.6 ? 1 + int(m - 1) : -1;
	const els = Array.from({ length: m }, (_, i) => ({
		deleg: r() < 0.6 ? h() : null,
		capAttr: r() < 0.25 ? h() : null,
		// listeners added by an attachment, in order: kind 'n' (addEventListener) or 'm' (`on`),
		// and the phase
		lis: Array.from({ length: int(3) }, () => ({ ...h(), kind: r() < 0.5 ? 'n' : 'm', cap: r() < 0.3 })),
		disabled: i === disabledAt
	}));
	// a disabled element always has a delegated handler (event.delegate.disabled)
	if (disabledAt >= 0 && !els[disabledAt].deleg) els[disabledAt].deleg = h();
	// do not generate a native or managed listener that stops propagation before a bubble-phase
	// managed listener of its node (`native_stop_example`)
	for (const e of els) {
		const lis = [...(e.capAttr ? [{ ...e.capAttr, kind: 'm', cap: true }] : []), ...e.lis];
		let stopped = false;
		for (const l of lis) {
			if (!l.cap && l.kind === 'm' && stopped) l.mode = 0;
			if (!l.cap && l.mode !== 0) stopped = true;
		}
		const lastBubbleManaged = e.lis.findLastIndex((l) => l.kind === 'm' && !l.cap);
		e.lis.forEach((l, i) => {
			if (!l.cap && i < lastBubbleManaged) l.mode = 0;
		});
	}
	const targetNatives = Array.from({ length: int(3) }, h);
	const special = () => (r() < 0.5 ? h() : null);
	return { els, targetNatives, body: special(), doc: special(), win: special() };
}

function logPath(c) {
	const lis = (e) => [
		...(e.capAttr ? [`Lis.managed "click" true ${e.capAttr.id}`] : []),
		...e.lis.map((l) => `Lis.${l.kind === 'n' ? 'native' : 'managed'} "click" ${l.cap} ${l.id}`)
	];
	return [
		...c.els.map(
			(e) => `⟨${leanList(lis(e))}, ${e.deleg ? `[("click", ${e.deleg.id})]` : '[]'}, ${e.disabled}, false⟩`
		),
		`⟨[.root "click"] ++ ${leanList(c.targetNatives.map((x) => `Lis.native "click" false ${x.id}`))}, [], false, false⟩`,
		`sp ${leanList(c.body ? [c.body.id] : [])} false []`,
		`(⟨[], [], false, false⟩ : DNode Nat)`,
		`sp ${leanList(c.doc ? [c.doc.id] : [])} true [.root "click"]`,
		`sp ${leanList(c.win ? [c.win.id] : [])} true []`
	];
}

function allHandlers(c) {
	return [
		...c.els.flatMap((e) => [e.deleg, e.capAttr, ...e.lis]),
		...c.targetNatives,
		c.body,
		c.doc,
		c.win
	].filter(Boolean);
}

function logEvals(c) {
	const all = allHandlers(c);
	const stops = all.filter((x) => x.mode === 1).map((x) => x.id);
	const imms = all.filter((x) => x.mode === 2).map((x) => x.id);
	const p = leanList(logPath(c));
	return [
		`#eval IO.println (toString ((xDispatch (⟨⟨${p}, "click", fun h => ${leanList(stops)}.contains h⟩, ` +
			`fun h => ${leanList(imms)}.contains h, fun _ => false⟩ : XEnv Nat) true).base.log.map (·.h)))`,
		`#eval IO.println (toString ((rlog (⟨${p}, "click", fun _ => false⟩ : DEnv Nat) true).map (·.h)))`,
		`#eval IO.println (toString [noGlobalSkipB (⟨${p}, "click", fun _ => false⟩ : DEnv Nat)])`
	];
}

/** The conclusion of `full_log_imm`: the calls are `rlog` when no handler that runs stops;
 *  otherwise `rlog` up to and including the first handler that stops, then (for
 *  `stopPropagation()` only) other listeners of its node and phase. */
function checkFullLog(c, got, req) {
	const byId = new Map(allHandlers(c).map((x) => [x.id, x]));
	const first = got.findIndex((id) => byId.get(id).mode !== 0);
	if (first < 0) {
		if (JSON.stringify(got) !== JSON.stringify(req)) throw new Error(`full_log_nostop: ${got} vs ${req}`);
		return;
	}
	if (JSON.stringify(got.slice(0, first + 1)) !== JSON.stringify(req.slice(0, first + 1)))
		throw new Error(`full_log_imm prefix: ${got} vs ${req}`);
	if (byId.get(got[first]).mode === 2 && got.length !== first + 1) throw new Error(`full_log_imm imm: ${got}`);
}

/** The requirements whose situation the test contains, and a description of it. */
function logFeatures(c, expected) {
	const ran = new Set(expected);
	const byId = new Map(allHandlers(c).map((x) => [x.id, x]));
	const stopsRun = (x) => x && ran.has(x.id) && x.mode !== 0;
	const spec = ['event.delegate.path-order'];
	const words = [];
	const anyCap = c.els.some((e) => e.capAttr || e.lis.some((l) => l.cap));
	if (anyCap) {
		spec.push('event.delegate.capture-first');
		words.push('capture-phase listeners');
	}
	if (c.els.some((e) => e.lis.some((l) => l.kind === 'n' && !l.cap))) {
		spec.push('event.delegate.after-native');
		words.push('native bubble-phase listeners');
	}
	if (c.els.some((e) => e.lis.some((l) => l.kind === 'm' && !l.cap))) {
		spec.push('event.delegate.managed-boundary');
		words.push('bubble-phase managed listeners');
	}
	if (c.els.some((e) => e.deleg && e.lis.length)) spec.push('event.delegate.same-node');
	if (c.targetNatives.length) {
		spec.push('event.delegate.root-listener-order');
		words.push('listeners added to the mount target after mount');
	}
	if (c.els.some((e) => e.disabled)) {
		spec.push('event.delegate.disabled');
		words.push('a disabled ancestor with a delegated handler');
	}
	if (c.body || c.doc || c.win) {
		spec.push('event.special.after-delegated');
		words.push('onclick on svelte:body, svelte:document or svelte:window');
	}
	const stopping = [...ran].map((id) => byId.get(id)).filter((x) => x.mode !== 0);
	if (stopping.length) {
		spec.push('event.delegate.stop');
		words.push(stopping[0].mode === 2 ? 'a handler that calls stopImmediatePropagation()' : 'a handler that calls stopPropagation()');
	}
	if (c.els.some((e) => e.lis.some((l) => l.kind === 'm' && stopsRun(l)))) spec.push('event.delegate.stop-managed');
	if (c.els.some((e, i) => i > 0 && e.lis.some((l) => l.kind === 'n' && !l.cap && stopsRun(l))))
		spec.push('event.delegate.native-stop');
	return { spec, words };
}

function logFiles(c, expected, name) {
	const feat = logFeatures(c, expected);
	const special = (tag, x) => (x ? `<svelte:${tag} onclick={h(${x.id}, ${x.mode})} />\n` : '');
	let markup = '';
	const n = c.els.length;
	for (let i = n - 1; i >= 0; i--) {
		const e = c.els[i];
		let a = '';
		if (e.disabled) a += ' disabled';
		if (e.deleg) a += ` onclick={h(${e.deleg.id}, ${e.deleg.mode})}`;
		if (e.capAttr) a += ` onclickcapture={h(${e.capAttr.id}, ${e.capAttr.mode})}`;
		if (e.lis.length)
			a += ` {@attach lis(${e.lis.map((l) => `['${l.kind}', ${l.cap}, h(${l.id}, ${l.mode})]`).join(', ')})}`;
		if (i === 0) a += ' data-target';
		const tag = e.disabled ? 'button' : 'span';
		markup += `${'\t'.repeat(n - 1 - i)}<${tag}${a}>${i === 0 ? `</${tag}>` : ''}\n`;
	}
	for (let i = 1; i < n; i++) markup += `${'\t'.repeat(n - 1 - i)}</${c.els[i].disabled ? 'button' : 'span'}>\n`;
	const main =
		`<script>\n\timport { on } from 'svelte/events';\n\n\tconst L = (globalThis.__log = []);\n` +
		`\tconst h = (globalThis.__h = (id, mode) => (e) => {\n\t\tL.push(id);\n` +
		`\t\tif (mode === 1) e.stopPropagation();\n\t\telse if (mode === 2) e.stopImmediatePropagation();\n\t});\n` +
		`\tconst lis = (...spec) => (el) => {\n\t\tconst offs = [];\n` +
		`\t\tfor (const [kind, capture, f] of spec) {\n` +
		`\t\t\tif (kind === 'n') el.addEventListener('click', f, capture);\n` +
		`\t\t\telse offs.push(on(el, 'click', f, { capture }));\n\t\t}\n` +
		`\t\treturn () => offs.forEach((off) => off());\n\t};\n</script>\n\n` +
		special('body', c.body) +
		special('document', c.doc) +
		special('window', c.win) +
		markup;
	const test =
		HEADER +
		`import { defineTest } from '#harness';\n\n` +
		`/** Listeners added with addEventListener on the mount target after mount: id and whether the\n` +
		` *  handler calls stopPropagation() (1) or stopImmediatePropagation() (2). */\n` +
		`const targetListeners = ${JSON.stringify(c.targetNatives.map((x) => [x.id, x.mode]))};\n\n` +
		`/** The handlers called by a click on the innermost element, in order, as \`xDispatch\` computes\n` +
		` *  them: the log that the requirements call for (\`rlog\`), up to the first handler that stops\n` +
		` *  (\`full_log_nostop\`, \`full_log_imm\`, on a path that satisfies \`NoGlobalSkip\`,\n` +
		` *  SvelteRender/Rows1112AllLog.lean). */\n` +
		`const expected = ${JSON.stringify(expected)};\n\n` +
		`export default defineTest({\n` +
		`\tspec: ${JSON.stringify(feat.spec)},\n` +
		`\tdescription: ${JSON.stringify(
			`a click on an element with delegated handlers${feat.words.length ? `, ${feat.words.join(', ')}` : ''} runs the whole log that the requirements call for, up to the first handler that stops propagation, as the model computes (generated from the Lean model, seed ${seed}/${name})`
		)},\n` +
		`\tkind: 'runtime',\n\tmodes: ['client'],\n\n` +
		`\ttest({ target, assert, flushSync }) {\n` +
		`\t\tconst added = targetListeners.map(([id, mode]) => globalThis.__h(id, mode));\n` +
		`\t\ttry {\n\t\t\tflushSync();\n` +
		`\t\t\tfor (const f of added) target.addEventListener('click', f);\n` +
		`\t\t\tconst t = /** @type {HTMLElement} */ (target.querySelector('[data-target]'));\n` +
		`\t\t\tt.click();\n\t\t\tflushSync();\n` +
		`\t\t\tassert.deepEqual(globalThis.__log, expected);\n` +
		`\t\t} finally {\n\t\t\tfor (const f of added) target.removeEventListener('click', f);\n` +
		`\t\t\tdelete globalThis.__log;\n\t\t\tdelete globalThis.__h;\n\t\t}\n\t}\n});\n`;
	return { 'main.svelte': main, 'test.js': test };
}

/* --------------------------------------------------------------------------------- fwd */

const FNS = ['a', 'b', 'c'];

function genFwd(r) {
	const int = (n) => Math.floor(r() * n);
	const pick = () => FNS[int(FNS.length)];
	// the props of the parent before and after a button changes them; the component's own
	// attributes before and after the spread; whether it declares `onclick`
	// an element has at most one attribute of a name (attribute_duplicate)
	const side = r();
	return {
		declared: r() < 0.3,
		before: side < 0.35 ? pick() : null,
		after: side >= 0.35 && side < 0.6 ? pick() : null,
		first: r() < 0.85 ? pick() : null,
		second: r() < 0.85 ? pick() : null
	};
}

/** The handler of `onclick` on the element: the value of the key in the merged object of the
 *  attributes `before`, the rest props and `after` (`forward_handler`, `spread_handler_reach`): the
 *  last of them that has the key; the rest props have it unless the component declares it. */
function fwdHandler(c, prop) {
	let v = null;
	if (c.before) v = c.before;
	if (!c.declared && prop) v = prop;
	if (c.after) v = c.after;
	return v;
}

function fwdFiles(c, name) {
	const child =
		`<script>\n\tlet { ${c.declared ? 'onclick, ' : ''}label, ...rest } = $props();\n` +
		`\tconst f = globalThis.__f;\n</script>\n\n` +
		`<span${c.before ? ` onclick={f.${c.before}}` : ''} {...rest}${c.after ? ` onclick={f.${c.after}}` : ''} data-target>{label}</span>\n`;
	const main =
		`<script>\n\timport Child from './Child.svelte';\n\n\tconst calls = (globalThis.__calls = []);\n` +
		`\tconst f = (globalThis.__f = { a: () => calls.push('a'), b: () => calls.push('b'), c: () => calls.push('c') });\n` +
		`\tlet second = $state(false);\n` +
		`\tconst props = $derived(second ? ${c.second ? `{ onclick: f.${c.second} }` : '{}'} : ${c.first ? `{ onclick: f.${c.first} }` : '{}'});\n` +
		`</script>\n\n<button onclick={() => (second = true)}>change</button>\n<Child {...props} label="go" />\n`;
	const expected = [fwdHandler(c, c.first), fwdHandler(c, c.second)].map((x) => (x ? [x] : []));
	const test =
		HEADER +
		`import { defineTest } from '#harness';\n\n` +
		`/** The functions called by a click on the element before and after the parent changes its\n` +
		` *  props: the value of \`onclick\` in the last merged object, and only it (\`forward_handler\`,\n` +
		` *  \`spread_handler_reach\`, \`spread_dispatch\`, SvelteRender/Rows1112AllForward.lean;\n` +
		` *  computed from those conclusions). */\n` +
		`const expected = ${JSON.stringify(expected)};\n\n` +
		`export default defineTest({\n` +
		`\tspec: ['event.component.forward', 'event.component.no-listener', 'event.spread.handler', 'event.spread.delegated', 'event.spread.update', 'event.spread.precedence'],\n` +
		`\tdescription: ${JSON.stringify(
			`a component that spreads its rest props onto an element between attributes forwards the parent's onclick prop as the handler of the element unless it declares the prop, the last attribute or spread property named onclick wins, a change of the prop changes the handler and only the current handler is called (expected values from the conclusions of forward_handler, spread_handler_reach and spread_dispatch, ${name})`
		)},\n` +
		`\tkind: 'runtime',\n\tmodes: ['client'],\n\n` +
		`\ttest({ target, assert, flushSync }) {\n` +
		`\t\ttry {\n\t\t\tflushSync();\n` +
		`\t\t\tconst t = /** @type {HTMLElement} */ (target.querySelector('[data-target]'));\n` +
		`\t\t\tconst got = [];\n` +
		`\t\t\tt.click();\n\t\t\tflushSync();\n\t\t\tgot.push(globalThis.__calls.splice(0));\n` +
		`\t\t\ttarget.querySelector('button')?.click();\n\t\t\tflushSync();\n` +
		`\t\t\tt.click();\n\t\t\tflushSync();\n\t\t\tgot.push(globalThis.__calls.splice(0));\n` +
		`\t\t\tassert.deepEqual(got, expected);\n` +
		`\t\t} finally {\n\t\t\tdelete globalThis.__calls;\n\t\t\tdelete globalThis.__f;\n\t\t}\n\t}\n});\n`;
	return { 'main.svelte': main, 'Child.svelte': child, 'test.js': test };
}

/* ----------------------------------------------------------------------------- bindings */

// The group values and option values: distinct Strings (`Distinct`, and `SameStrict` holds: no
// `+0` or `-0`).
const VALS = ['x', 'y', 'z'];

/** A sequence of steps: an assignment of the bound value by the program (a button), or a change
 *  by the user (the property set, then the event). */
function genSteps(r, kind) {
	const int = (n) => Math.floor(r() * n);
	const pool = {
		group: [[], ['x'], ['y', 'z'], ['z', 'x'], ['x', 'y', 'z'], null, ['w']],
		radio: ['x', 'y', 'z', 'w', null],
		select: ['x', 'y', 'z', 'w', null],
		multi: [[], ['x'], ['y', 'z'], ['x', 'z'], null, 'x'],
		// a nullish bound value of a content binding is assigned the property by the binding effect
		// (bind.content.nullish), which is not on the machine: not generated
		content: ['a', 'bc', '', 3]
	}[kind];
	return Array.from({ length: 3 + int(3) }, () =>
		r() < 0.55 ? { prog: pool[int(pool.length)] } : { user: kind === 'content' ? ['u', 'vw'][int(2)] : int(3) }
	);
}

const includes = (v, g) => Array.isArray(v) ? v.includes(g) : typeof v === 'string' ? v.includes(g) : false;

/** The element after each flush, from the conclusions of the theorems: `group_shows_after_flush`
 *  (each checkbox checked when the bound value includes its value; a falsy value counts as an
 *  empty Array), `radio_shows_after_flush` (the last member whose value is the same as the bound
 *  value, none otherwise), `select_shows_after_flush` (the first such option, none otherwise),
 *  `multi_shows_after_flush` (for an Array, each option selected when the Array includes its value)
 *  and `multi_keeps_invalid` (otherwise the selection as it was), `content_shows_after_flush` (the
 *  String of the bound value, or the text as it was for a nullish one). The user's changes give
 *  the bound value that the listener of the model assigns, by its definition (step 3 of
 *  sec-bindgroup, ReadSelection of sec-bindselectvalue, step 1 of sec-bindcontent). With
 *  `initEl`, the element after the setup (`select_setup_selected`, `multi_setup_keeps`). */
function bindExpected(kind, init, steps, initEl) {
	let v = init;
	let el;
	const show = () => {
		if (kind === 'group') el = VALS.map((g) => (v ? includes(v, g) : false));
		else if (kind === 'radio') {
			const i = VALS.findLastIndex((g) => g === v);
			el = i;
		} else if (kind === 'select') el = VALS.findIndex((g) => g === v);
		else if (kind === 'multi') {
			if (Array.isArray(v)) el = VALS.map((g) => v.includes(g));
		} else if (kind === 'content') {
			if (v != null) el = String(v);
		}
	};
	if (kind === 'multi') el = VALS.map(() => false);
	if (kind === 'content') el = 'init';
	if (initEl !== undefined) {
		// the setup with an undefined bound value: the selection is left as it is, and the option
		// value of the selected option (an Array of those of the selected options, or nothing when
		// none is selected) is assigned
		el = Array.isArray(initEl) ? initEl.slice() : initEl;
		if (kind === 'select') v = VALS[initEl];
		else if (initEl.some(Boolean)) v = VALS.filter((_, i) => initEl[i]);
	} else show();
	const states = [[v, el]];
	for (const s of steps) {
		if ('prog' in s) v = s.prog;
		else if (kind === 'group') {
			const checked = el.slice();
			checked[s.user] = !checked[s.user];
			v = VALS.filter((_, i) => checked[i]);
			el = checked;
		} else if (kind === 'radio' || kind === 'select') {
			v = VALS[s.user];
			el = s.user;
		} else if (kind === 'multi') {
			const sel = el.slice();
			sel[s.user] = !sel[s.user];
			v = VALS.filter((_, i) => sel[i]);
			el = sel;
		} else if (kind === 'content') {
			v = s.user;
			el = s.user;
		}
		show();
		states.push([v, Array.isArray(el) ? el.slice() : el]);
	}
	return states;
}

const BIND = {
	group: {
		init: ['y'],
		markup: `{#each vals as g}<input type="checkbox" value={g} bind:group={v} />{/each}`,
		read: `[...target.querySelectorAll('input')].map((i) => i.checked)`,
		user: `const i = target.querySelectorAll('input')[step.user];\n\t\t\t\t\ti.checked = !i.checked;\n\t\t\t\t\ti.dispatchEvent(new window.Event('change', { bubbles: true }));`,
		spec: ['bind.group.checkbox', 'bind.group.order', 'bind.runtime.update'],
		thm: 'group_shows_after_flush'
	},
	radio: {
		init: 'z',
		markup: `{#each vals as g}<input type="radio" name="r" value={g} bind:group={v} />{/each}`,
		read: `[...target.querySelectorAll('input')].findIndex((i) => i.checked)`,
		user: `const i = target.querySelectorAll('input')[step.user];\n\t\t\t\t\ti.checked = true;\n\t\t\t\t\ti.dispatchEvent(new window.Event('change', { bubbles: true }));`,
		spec: ['bind.group.radio', 'bind.runtime.update'],
		thm: 'radio_shows_after_flush'
	},
	select: {
		init: 'y',
		markup: `<select bind:value={v}>{#each vals as g}<option value={g}>{g}</option>{/each}</select>`,
		read: `target.querySelector('select').selectedIndex`,
		user: `const s = target.querySelector('select');\n\t\t\t\t\ts.selectedIndex = step.user;\n\t\t\t\t\ts.dispatchEvent(new window.Event('change', { bubbles: true }));`,
		spec: ['bind.select.single', 'bind.select.no-match', 'bind.select.change-event', 'bind.runtime.update'],
		thm: 'select_shows_after_flush'
	},
	multi: {
		init: [],
		markup: `<select multiple bind:value={v}>{#each vals as g}<option value={g}>{g}</option>{/each}</select>`,
		read: `[...target.querySelectorAll('option')].map((o) => o.selected)`,
		user: `const o = target.querySelectorAll('option')[step.user];\n\t\t\t\t\to.selected = !o.selected;\n\t\t\t\t\ttarget.querySelector('select').dispatchEvent(new window.Event('change', { bubbles: true }));`,
		spec: ['bind.select.multiple', 'bind.select.multiple-nullish', 'bind.select.multiple-invalid', 'bind.runtime.update'],
		thm: 'multi_shows_after_flush and multi_keeps_invalid'
	},
	content: {
		init: 'init',
		markup: `<div contenteditable="true" bind:textContent={v}></div>`,
		read: `target.querySelector('div').textContent`,
		user: `const d = target.querySelector('div');\n\t\t\t\t\td.textContent = step.user;\n\t\t\t\t\td.dispatchEvent(new window.Event('input', { bubbles: true }));`,
		spec: ['bind.content.set', 'bind.content.input-event', 'bind.runtime.update'],
		thm: 'content_shows_after_flush'
	}
};

/** The number of runs of the binding effect of a `select multiple` with a bound value that is
 *  neither nullish nor an Array, each of which emits `select_multiple_invalid_value`
 *  (bind.select.multiple-invalid): the effect runs when an assignment changes the bound value. */
function invalidRuns(init, steps) {
	let v = init;
	let n = 0;
	for (const s of steps) {
		if (!('prog' in s)) {
			v = null;
			continue;
		}
		const changed = Array.isArray(s.prog) || s.prog !== v;
		v = s.prog;
		if (changed && typeof v === 'string') n++;
	}
	return n;
}

/** A setup with an undefined bound value (`select-setup`, `multi-setup`): which options have the
 *  `selected` attribute. A single `select` always has a selected option (the first one by
 *  default, HTML's selectedness setting algorithm). */
function genSetup(r, kind) {
	if (kind === 'select') {
		const k = Math.floor(r() * (VALS.length + 1));
		return k === VALS.length ? { attr: [], initEl: 0 } : { attr: [k], initEl: k };
	}
	// no option selected (nothing is assigned) or a non-empty selection
	const none = r() < 0.4;
	const sel = VALS.map(() => !none && r() < 0.5);
	if (!none && !sel.some(Boolean)) sel[Math.floor(r() * VALS.length)] = true;
	return { attr: sel.flatMap((b, i) => (b ? [i] : [])), initEl: sel };
}

const UNDEF = '<undefined>';

function bindFiles(kind, steps, name, setup) {
	const B = BIND[kind];
	const init = setup ? undefined : B.init;
	const states = bindExpected(kind, init, steps, setup?.initEl).map(([v, el]) => [v === undefined ? UNDEF : v, el]);
	const afterSetup = states[0][0] === UNDEF ? undefined : states[0][0];
	const warns = kind === 'multi' ? invalidRuns(afterSetup, steps) : 0;
	const markup = setup
		? `<select${kind === 'multi' ? ' multiple' : ''} bind:value={v}>${VALS.map((g, i) => `<option value="${g}"${setup.attr.includes(i) ? ' selected' : ''}>${g}</option>`).join('')}</select>`
		: B.markup;
	const spec = setup
		? kind === 'select'
			? ['bind.select.initial-undefined', 'bind.select.single', 'bind.select.no-match', 'bind.select.change-event', 'bind.runtime.update']
			: ['bind.select.multiple-initial-undefined', 'bind.select.multiple', 'bind.select.multiple-nullish', 'bind.select.multiple-invalid', 'bind.runtime.update']
		: B.spec;
	const thm = setup ? `${kind === 'select' ? 'select_setup_selected' : 'multi_setup_keeps'} and ${B.thm}` : B.thm;
	const main =
		`<script>\n\tconst vals = ${JSON.stringify(VALS)};\n\tlet v = $state(${setup ? '' : JSON.stringify(B.init)});\n` +
		`\tglobalThis.__set = (x) => (v = x);\n\tglobalThis.__get = () => (v === undefined ? ${JSON.stringify(UNDEF)} : $state.snapshot(v));\n</script>\n\n` +
		`${markup}\n`;
	const test =
		HEADER +
		`import { defineTest } from '#harness';\n\n` +
		`/** The steps: an assignment of the bound value by the program, or a change of the element by\n` +
		` *  the user (the property, then the event). */\n` +
		`const steps = ${JSON.stringify(steps)};\n\n` +
		`/** The bound value and the element after the setup and after the flush of each step, as\n` +
		` *  ${thm} (SvelteRender/Rows1112AllBind.lean) give them (computed from those conclusions;\n` +
		` *  ${JSON.stringify(UNDEF)} stands for undefined). */\n` +
		`const expected = ${JSON.stringify(states)};\n\n` +
		`export default defineTest({\n` +
		`\tspec: ${JSON.stringify(spec)},\n` +
		`\tdescription: ${JSON.stringify(
			`${setup ? 'with an undefined bound value when the binding is set up, the selection is kept and its value assigned; then ' : ''}after each assignment of the bound value and each change by the user, followed by a flush, the element shows the bound value as ${thm} of the Lean model give it (${name})`
		)},\n` +
		`\tkind: 'runtime',\n\tmodes: ['client'],\n` +
		(warns ? `\truntimeWarnings: ${JSON.stringify(Array(warns).fill('select_multiple_invalid_value'))},\n` : '') +
		`\n\ttest({ target, assert, flushSync, window }) {\n` +
		`\t\ttry {\n\t\t\tflushSync();\n` +
		`\t\t\tconst got = [[globalThis.__get(), ${B.read}]];\n` +
		`\t\t\tfor (const step of steps) {\n` +
		`\t\t\t\tif ('prog' in step) globalThis.__set(step.prog);\n` +
		`\t\t\t\telse {\n\t\t\t\t\t${B.user}\n\t\t\t\t}\n` +
		`\t\t\t\tflushSync();\n` +
		`\t\t\t\tgot.push([globalThis.__get(), ${B.read}]);\n\t\t\t}\n` +
		`\t\t\tassert.deepEqual(got, expected);\n` +
		`\t\t} finally {\n\t\t\tdelete globalThis.__set;\n\t\t\tdelete globalThis.__get;\n\t\t}\n\t}\n});\n`;
	return { 'main.svelte': main, 'test.js': test };
}

/* -------------------------------------------------------------------------------- main */

const tests = {};
const logs = [];
for (let i = 0; i < count; i++) logs.push(genLog(rng(hash(`${seed}/log/${i}`))));
const results = runLean(logs.flatMap(logEvals));
for (let i = 0; i < count; i++) {
	const got = results[3 * i];
	const req = results[3 * i + 1];
	if (results[3 * i + 2][0] !== true) throw new Error(`log/${i}: the path does not satisfy NoGlobalSkip`);
	checkFullLog(logs[i], got, req);
	tests[`log-${pad(i)}`] = logFiles(logs[i], got, `log/${i}`);
}
for (let i = 0; i < count; i++) tests[`fwd-${pad(i)}`] = fwdFiles(genFwd(rng(hash(`${seed}/fwd/${i}`))), `fwd/${i}`);
const nBind = Math.max(2, Math.floor(count / 2));
for (const kind of Object.keys(BIND)) {
	for (let i = 0; i < nBind; i++) {
		tests[`${kind}-${pad(i)}`] = bindFiles(kind, genSteps(rng(hash(`${seed}/${kind}/${i}`)), kind), `${kind}/${i}`);
	}
}
for (const kind of ['select', 'multi']) {
	for (let i = 0; i < nBind; i++) {
		const r = rng(hash(`${seed}/${kind}-setup/${i}`));
		const setup = genSetup(r, kind);
		tests[`${kind}-setup-${pad(i)}`] = bindFiles(kind, genSteps(r, kind), `${kind}-setup/${i}`, setup);
	}
}

fs.rmSync(out, { recursive: true, force: true });
for (const [dir, files] of Object.entries(tests)) {
	fs.mkdirSync(path.join(out, dir), { recursive: true });
	for (const [f, text] of Object.entries(files)) fs.writeFileSync(path.join(out, dir, f), text);
}
console.log(`wrote ${Object.keys(tests).length} tests to ${path.relative(root, out)}`);
