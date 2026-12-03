#!/usr/bin/env node
// Generates conformance tests from the extended Lean models of bindings and events of
// SvelteRender (formal/lean/SvelteRender/BindEventsExt*.lean, spec/93-annex-d-formal/06-render.md,
// sec-annex-d-render-bindings-events-ext).
//
//   node tools/gen-lean-render-bindings-events-ext-tests.js [--count 12] [--seed 1] [--out DIR]
//
// Families, each test checking only observable behavior:
//
// * `xdispatch-NNN`: a random tree of elements (some of them a disabled `fieldset`) with `onclick`
//   handlers (as attributes or in spread objects, both delegated), `onclickcapture`, native and
//   managed listeners added in attachments, and handlers on `svelte:window`, `svelte:document` and
//   `svelte:body`; each handler does nothing, stops propagation, stops immediate propagation or
//   throws. For each element a bubbling and a non-bubbling `click` is dispatched; the model
//   (`xDispatch`) computes the labels of the handlers that run, `event.currentTarget` in each of
//   them, the exceptions reported by listeners and those rethrown in microtasks.
// * `hgroup-NNN`: `bind:group` of checkboxes or radio buttons, hydrated after a component placed
//   before the members toggled some checkboxes or checked one radio button (`hydrateGroup`; on the
//   client, `mountGroup`).
// * `selmulti-NNN`: `bind:value` of a `select multiple` whose options may be initially selected,
//   with assignments and user selections (`setupA`, `selectMultiple`, `step`).
// * `reset-NNN`: a form with bound controls that is reset, the `reset` event possibly canceled
//   (`resetRun`).
// * `resync-NNN`: a text input with a function binding whose setter keeps, rejects or upper-cases
//   the value; the value property before and after the tick that follows an `input` event
//   (`stepT`).
// * `server-NNN`: the server output of one binding (`serverBinding`).
// * `ws-NNN`: a fragment of text nodes, expression tags, elements and comments in a `p`, an `svg`,
//   an SVG `text` element or a `pre`; the text content after white space processing (`clean`), on
//   the client, after hydration and parsed from the server output.
// * `ns-NNN`: elements of the HTML, SVG and MathML namespaces at the root, in blocks and as
//   children; the namespace each one is created in (`inferNs`, `elementNs`).
// * `ro-NNN`: a read-only binding of the event table (media elements, `img`, `svelte:window`,
//   `svelte:document`) with a function binding that records every assignment; the property
//   changes, events (listened or not) are dispatched and the bound value is assigned; the bindings
//   of `svelte:window` and `svelte:document` are then destroyed with their component and receive an
//   event (`roRun`, `roByName`). Media elements are not destroyed: no requirement says whether
//   their bindings assign after the destruction.
// * `scroll-NNN`: `bind:scrollY` of `svelte:window` with `scroll` events and assignments made
//   550 ms after the previous step (`scrollSetup`, `scrollStep`).
//
// The model runs as `svelte-model bind-events-ext` (formal/lean/.lake/build/bin/svelte-model), or
// through `lake env lean --run tools/lean-render-bindings-events-ext-run.lean` when the executable
// does not provide the command or is older than the model files.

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
const count = Number(opt('count', 12));
const seed = Number(opt('seed', 1));
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-render-bindings-events-ext')));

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

function runModel(inputs) {
	const exe = path.join(lean, '.lake/build/bin/svelte-model');
	let hasCommand = false;
	// an executable older than the model files does not run the current model
	const models = fs.readdirSync(path.join(lean, 'SvelteRender')).filter((f) => f.startsWith('BindEvents'));
	const newest = Math.max(...models.map((f) => fs.statSync(path.join(lean, 'SvelteRender', f)).mtimeMs));
	if (fs.existsSync(exe) && fs.statSync(exe).mtimeMs >= newest) {
		try {
			hasCommand = execFileSync(exe, ['commands']).toString().includes('"bind-events-ext"');
		} catch {
			hasCommand = false;
		}
	}
	let text;
	if (hasCommand) {
		text = '[' + inputs.map((i) => execFileSync(exe, ['bind-events-ext'], { input: JSON.stringify(i) }).toString().trim()).join(',') + ']';
	} else {
		text = execFileSync('lake', ['env', 'lean', '--run', '../../tools/lean-render-bindings-events-ext-run.lean'], {
			cwd: lean,
			input: JSON.stringify(inputs),
			maxBuffer: 1 << 26
		}).toString();
	}
	const res = JSON.parse(text);
	if (!Array.isArray(res)) throw new Error(`model error: ${text}`);
	for (const r of res) if (r && !Array.isArray(r) && r.error) throw new Error(`model error: ${r.error}`);
	return res;
}

const HEADER =
	'// Generated by tools/gen-lean-render-bindings-events-ext-tests.js from the extended Lean models\n' +
	'// of bindings and events (formal/lean/SvelteRender/BindEventsExt*.lean, Annex D.6).\n' +
	'// Do not edit: regenerate.\n';

/** A JavaScript literal of a value of the model's JSON form (`{ undefined: true }` is undefined). */
const lit = (v) => (v === undefined || (v && typeof v === 'object' && !Array.isArray(v) && v.undefined) ? 'undefined' : JSON.stringify(v));
/** The model's JSON form of a value. */
const jv = (v) => (v === undefined ? { undefined: true } : v);
/** How the tests show a value: `JSON.stringify`, with undefined shown as `{"undefined":true}`. */
const show = (v) => JSON.stringify(v === undefined ? { undefined: true } : v);
const SHOW_FN = 'const show = (v) => JSON.stringify(v === undefined ? { undefined: true } : v);';

/* ------------------------------------------------------------------------------ xdispatch */

const TAGS = ['div', 'section', 'article', 'nav', 'fieldset'];

function genX(r) {
	const int = (n) => Math.floor(r() * n);
	let next = 0;
	const act = () => {
		const x = r();
		return x < 0.6 ? 'none' : x < 0.72 ? 'stop' : x < 0.84 ? 'imm' : 'throw';
	};
	const mk = (depth) => {
		const id = next++;
		const L = `e${id}`;
		const tag = TAGS[int(TAGS.length)];
		const el = { id, tag, disabled: tag === 'fieldset' && r() < 0.6, children: [], onclick: null, spread: false, capture: null, attach: [] };
		if (r() < 0.65) {
			el.onclick = { label: L, act: act() };
			el.spread = r() < 0.3;
		}
		if (r() < 0.2) el.capture = { label: L + 'c', act: act() };
		const na = int(3);
		for (let k = 0; k < na; k++) {
			const kind = ['native', 'nativeCapture', 'managed'][int(3)];
			el.attach.push({ kind, label: `${L}${kind === 'native' ? 'n' : kind === 'nativeCapture' ? 'nc' : 'm'}${k}`, act: act() });
		}
		if (depth < 3) {
			const nc = depth === 0 ? 1 + int(2) : int(3);
			for (let k = 0; k < nc; k++) el.children.push(mk(depth + 1));
		}
		return el;
	};
	const tops = [];
	const nt = 1 + int(2);
	for (let k = 0; k < nt; k++) tops.push(mk(0));
	const special = {};
	for (const [name, short] of [
		['window', 'w'],
		['document', 'd'],
		['body', 'b']
	]) {
		const ls = [];
		if (r() < 0.6) ls.push({ capture: false, label: short, act: act() });
		if (r() < 0.3) ls.push({ capture: true, label: short + 'c', act: act() });
		special[name] = ls;
	}
	return { tops, special };
}

function xSource(p) {
	const lines = [];
	lines.push('<script>');
	lines.push("\timport { on } from 'svelte/events';");
	lines.push('\t// a handler logs its label and event.currentTarget, and may stop propagation, stop');
	lines.push('\t// immediate propagation or throw an error whose code is its label');
	lines.push('\tconst H = (label, act) => (e) => {');
	lines.push('\t\tconsole.log(label);');
	lines.push('\t\t(globalThis.__currentTargets ??= []).push(e.currentTarget);');
	lines.push("\t\tif (act === 'stop') e.stopPropagation();");
	lines.push("\t\tif (act === 'imm') e.stopImmediatePropagation();");
	lines.push("\t\tif (act === 'throw') throw Object.assign(new Error(label), { code: label });");
	lines.push('\t};');
	lines.push('\t// a native listener, added with addEventListener');
	lines.push('\tconst native = (label, act, capture) => (node) => {');
	lines.push('\t\tconst f = H(label, act);');
	lines.push("\t\tnode.addEventListener('click', f, capture);");
	lines.push("\t\treturn () => node.removeEventListener('click', f, capture);");
	lines.push('\t};');
	lines.push('\t// a managed listener, added with `on` (sec-addmanagedlistener)');
	lines.push("\tconst managed = (label, act) => (node) => on(node, 'click', H(label, act));");
	lines.push('</script>');
	lines.push('');
	for (const name of ['window', 'document', 'body']) {
		const attrs = p.special[name].map((l) => `${l.capture ? 'onclickcapture' : 'onclick'}={H('${l.label}', '${l.act}')}`);
		if (attrs.length) lines.push(`<svelte:${name} ${attrs.join(' ')} />`);
	}
	const el = (e, ind) => {
		const attrs = [`id="e${e.id}"`];
		if (e.disabled) attrs.push('disabled');
		if (e.onclick && e.spread) attrs.push(`{...{ onclick: H('${e.onclick.label}', '${e.onclick.act}') }}`);
		else if (e.onclick) attrs.push(`onclick={H('${e.onclick.label}', '${e.onclick.act}')}`);
		if (e.capture) attrs.push(`onclickcapture={H('${e.capture.label}', '${e.capture.act}')}`);
		for (const a of e.attach) {
			if (a.kind === 'native') attrs.push(`{@attach native('${a.label}', '${a.act}', false)}`);
			else if (a.kind === 'nativeCapture') attrs.push(`{@attach native('${a.label}', '${a.act}', true)}`);
			else attrs.push(`{@attach managed('${a.label}', '${a.act}')}`);
		}
		const inner = e.children.map((c) => el(c, ind + '\t')).join('');
		return `${ind}<${e.tag} ${attrs.join(' ')}>${e.children.length ? '\n' + inner + ind : ''}</${e.tag}>\n`;
	};
	for (const t of p.tops) lines.push(el(t, '').trimEnd());
	return lines.join('\n') + '\n';
}

/** The listeners of an element, in the order in which they are added: the managed listener of
 *  `onclickcapture` when the element is created, then the attachments in source order. */
function xNode(e) {
	const listeners = [];
	if (e.capture) listeners.push(['managed', 'click', true, e.capture.label]);
	for (const a of e.attach) {
		if (a.kind === 'native') listeners.push(['native', 'click', false, a.label]);
		else if (a.kind === 'nativeCapture') listeners.push(['native', 'click', true, a.label]);
		else listeners.push(['managed', 'click', false, a.label]);
	}
	return { listeners, dels: e.onclick ? [['click', e.onclick.label]] : [], disabled: e.disabled };
}

function xInputs(p) {
	const acts = { stop: [], imm: [], throw: [] };
	const note = (h) => h.act !== 'none' && acts[h.act].push(h.label);
	const all = [];
	const walk = (e, ancestors) => {
		all.push({ e, ancestors });
		if (e.onclick) note(e.onclick);
		if (e.capture) note(e.capture);
		e.attach.forEach(note);
		for (const c of e.children) walk(c, [e, ...ancestors]);
	};
	for (const t of p.tops) walk(t, []);
	for (const name of ['window', 'document', 'body']) p.special[name].forEach(note);
	const spec = (name) => p.special[name].map((l) => ['managed', 'click', l.capture, l.label]);
	const inputs = [];
	for (const { e, ancestors } of all) {
		const pathNodes = [e, ...ancestors].map(xNode);
		pathNodes.push({ listeners: [['root', 'click']], dels: [] }); // the mount target
		pathNodes.push({ listeners: spec('body'), dels: [] });
		pathNodes.push({ listeners: [], dels: [] }); // html
		pathNodes.push({ listeners: [...spec('document'), ['root', 'click']], dels: [], global: true });
		pathNodes.push({ listeners: spec('window'), dels: [], global: true });
		for (const bubbles of [true, false])
			inputs.push({ family: 'xdispatch', type: 'click', bubbles, stops: acts.stop, imm: acts.imm, throws: acts.throw, path: pathNodes });
	}
	return { inputs, elements: all.map((x) => x.e.id) };
}

function xReqs(p) {
	const reqs = new Set(['event.delegate.path-order', 'event.delegate.current-target', 'event.delegate.bubbles-only']);
	const all = [];
	const walk = (e) => {
		all.push(e);
		e.children.forEach(walk);
	};
	p.tops.forEach(walk);
	const hs = all.flatMap((e) => [e.onclick, e.capture, ...e.attach].filter(Boolean)).concat(Object.values(p.special).flat());
	if (hs.some((h) => h.act === 'stop' || h.act === 'imm')) reqs.add('event.delegate.stop');
	if (hs.some((h) => h.act === 'throw')) reqs.add('event.delegate.errors');
	if (all.some((e) => e.disabled)) reqs.add('event.delegate.disabled');
	if (all.some((e) => e.spread)) reqs.add('event.spread.delegated');
	if (all.some((e) => e.capture || e.attach.some((a) => a.kind === 'nativeCapture'))) reqs.add('event.delegate.capture-first');
	if (all.some((e) => e.attach.some((a) => a.kind === 'native'))) reqs.add('event.delegate.after-native');
	if (all.some((e) => e.attach.some((a) => a.kind === 'managed'))) reqs.add('event.delegate.managed-boundary').add('event.delegate.same-node');
	if (Object.values(p.special).some((ls) => ls.length)) reqs.add('event.special.after-delegated');
	return [...reqs];
}

function xTest(p, results, ids, id) {
	const enc = (res) => ({
		log: res.log,
		currentTarget: res.currentTarget,
		reported: [...res.errs.map((c) => ['listener', c]), ...res.micro.map((c) => ['later', c])]
	});
	const expected = ids.map((n, k) => ({ id: `e${n}`, bubbling: enc(results[2 * k]), nonBubbling: enc(results[2 * k + 1]) }));
	const throws = expected.some((x) => x.bubbling.reported.length || x.nonBubbling.reported.length);
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** For each element, for a bubbling and a non-bubbling click: the labels of the handlers that run,
 *  in order, the index on the event path (the element, its ancestors, the mount target, body, html,
 *  document, window) of event.currentTarget in each of them, and the exceptions reported by the
 *  listeners ("listener") and rethrown in microtasks ("later"), as the model computes them
 *  (SvelteRender/BindEventsExtDispatch.lean, \`xDispatch\`). */
const expected = ${JSON.stringify(expected, null, '\t')};

export default defineTest({
	spec: ${JSON.stringify(xReqs(p))},
	description: ${JSON.stringify(`Handlers that stop propagation, stop immediate propagation or throw: the handlers that run, event.currentTarget in each and the reported exceptions, as the model dispatches the click (generated from the Lean model, seed ${id}; only the client and hydrate modes run)${throws ? '; the test throws an error with a known code once it has observed the reports, because the harness records reported exceptions as uncaught errors' : ''}`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],${throws ? "\n\truntimeError: 'event_test_errors_reported'," : ''}

	async test({ target, assert, flushSync, logs, window }) {
		flushSync();
		/** @type {unknown[]} */
		const reported = [];
		/** @param {ErrorEvent} e */
		const on_window = (e) => reported.push(['listener', e.error?.code]);
		/** @param {any} e */
		const on_process = (e) => reported.push(['later', e?.code]);
		window.addEventListener('error', on_window);
		globalThis.process?.on('uncaughtException', on_process);
		try {
			for (const x of expected) {
				const el = target.querySelector('#' + x.id);
				const path = [];
				for (let n = el; n; n = n.parentNode) path.push(n);
				path.push(window);
				for (const [bubbles, exp] of [[true, x.bubbling], [false, x.nonBubbling]]) {
					const what = (bubbles ? 'bubbling' : 'non-bubbling') + ' click on ' + x.id;
					const before = logs.length;
					const currentTargets = (globalThis.__currentTargets = []);
					reported.length = 0;
					el.dispatchEvent(new window.MouseEvent('click', { bubbles }));
					await new Promise((resolve) => setTimeout(resolve, 0));
					assert.deepEqual(logs.slice(before), exp.log, 'handlers of a ' + what);
					assert.deepEqual(currentTargets.map((t) => path.indexOf(t)), exp.currentTarget, 'currentTarget in the handlers of a ' + what);
					assert.deepEqual(reported, exp.reported, 'exceptions of a ' + what);
				}
			}
		} finally {
			window.removeEventListener('error', on_window);
			globalThis.process?.off('uncaughtException', on_process);
			delete globalThis.__currentTargets;
		}${
			throws
				? `
		throw Object.assign(new Error('the exceptions were reported'), { code: 'event_test_errors_reported' });`
				: ''
		}
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ hgroup */

function genHGroup(r) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const checkbox = r() < 0.7;
	const pool = ['a', 'b', 'c', 'd', 1, 2];
	const values = [];
	const nv = 2 + int(3);
	while (values.length < nv) {
		const v = pick(pool);
		if (!values.includes(v)) values.push(v);
	}
	let bound;
	if (checkbox) bound = values.filter(() => r() < 0.4);
	else bound = r() < 0.2 ? null : pick(values);
	let toggled;
	if (checkbox) {
		toggled = values.map(() => r() < 0.35);
		// the interesting case: a member other than the first is toggled, the first is not
		if (r() < 0.5) {
			toggled[0] = false;
			toggled[1 + int(values.length - 1)] = true;
		}
	} else {
		// a user can only check a radio button: at most one member that the server did not check
		toggled = values.map(() => false);
		const unchecked = values.map((v, i) => i).filter((i) => values[i] !== bound);
		if (unchecked.length && r() < 0.85) toggled[pick(unchecked)] = true;
	}
	return { checkbox, values, bound, toggled };
}

function hgroupFiles(p) {
	return {
		'Typist.svelte': `<script>
	// a user who toggles some server-rendered members before hydration reaches them; on the client
	// the members do not exist yet
	const toggled = ${JSON.stringify(p.toggled)};
	if (typeof document !== 'undefined') {
		const inputs = document.querySelectorAll('main input');
		toggled.forEach((t, i) => {
			if (t && inputs[i]) inputs[i].checked = !inputs[i].checked;
		});
	}
</script>
`,
		'main.svelte': `<script>
	import Typist from './Typist.svelte';
	let value = $state(${lit(p.bound)});
	const values = ${JSON.stringify(p.values)};
</script>

<Typist />
{#each values as v}<input type="${p.checkbox ? 'checkbox' : 'radio'}" bind:group={value} value={v} />{/each}
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
`
	};
}

function hgroupTest(p, res, id) {
	const enc = (x) => ({ value: show(x.bound), checked: x.checked });
	const expected = { client: enc(res.mount), hydrate: enc(res.hydrate) };
	// a radio group in which two members stay checked after hydration (the member the server
	// checked and the one the user checked before it, when the value derived from the DOM is the old
	// value) is in a state that bind.group.radio excludes: bind.hydrate.group and
	// state.equality.strict lead to it, so the checked properties are not asserted then (a defect of
	// the specification, see the report of this model)
	const radioClash = !p.checkbox && res.hydrate.checked.filter(Boolean).length > 1;
	const reqs = ['bind.hydrate.group', 'bind.server.group', 'state.equality.strict'];
	reqs.push(p.checkbox ? 'bind.group.checkbox' : 'bind.group.radio');
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The members' group values, the members the user toggled before hydration, and the bound value
 *  (as \`JSON.stringify\` shows it) and the members' checked properties after a client mount and
 *  after hydration, as the model computes them (SvelteRender/BindEventsExtBindings.lean,
 *  \`mountGroup\`, \`hydrateGroup\`). */
const toggled = ${JSON.stringify(p.toggled)};
const expected = ${JSON.stringify(expected)};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`Hydrating bind:group of ${p.checkbox ? 'checkboxes' : 'radio buttons'} after the user ${p.checkbox ? 'toggled' : 'checked'} ${p.toggled.some((t) => t) ? 'some members' : 'no member'}: the binding assigns the value derived from the members, whose assignment runs the binding effects again when it changes the bound value, as the model computes it (generated from the Lean model, seed ${id}; on the client the members do not exist before the mount${radioClash ? '; after hydration the checked properties are not asserted, because the members the server and the user checked both stay checked, which bind.group.radio excludes' : ''})`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick, mode }) {
		await Promise.resolve();
		flushSync();
		await tick();
		const inputs = [...target.querySelectorAll('input')];
		const [output] = target.querySelectorAll('output');
		const x = expected[mode];
		assert.equal(output.textContent, x.value, 'bound value (toggled before hydration: ' + JSON.stringify(toggled) + ')');
		${radioClash ? "if (mode === 'client') " : ''}assert.deepEqual(inputs.map((i) => i.checked), x.checked, 'checked properties');
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ selmulti */

function genSelMulti(r) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const options = ['a', 'b', 'c', 'd'].slice(0, 2 + int(3));
	const selected = options.map(() => r() < 0.3);
	const arr = () => [...options, 'z'].filter(() => r() < 0.4);
	const init = pick([undefined, undefined, null, arr(), arr(), []]);
	const steps = [];
	const n = 2 + int(4);
	for (let k = 0; k < n; k++) steps.push(r() < 0.5 ? { assign: r() < 0.2 ? pick([null, undefined]) : arr() } : { user: options.map(() => r() < 0.5) });
	return { options, selected, init, steps };
}

function selMultiSource(p) {
	const assigns = p.steps.filter((s) => 'assign' in s).map((s) => `\t\t() => { value = ${lit(s.assign)}; },`);
	const opts = p.options.map((o, i) => `<option value="${o}"${p.selected[i] ? ' selected' : ''}>${o}</option>`).join('');
	return `<script>
	let value = $state(${lit(p.init)});
	const steps = [
${assigns.join('\n')}
	];
	let step = 0;
</script>

<select multiple bind:value>${opts}</select>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
`;
}

function selMultiTest(p, res, id) {
	const expected = res.map((x) => ({ value: show(x.value), elem: x.elem }));
	const reqs = ['bind.select.multiple', 'bind.select.change-event', 'bind.target.select-multiple'];
	if (p.init === undefined && p.selected.some((s) => s)) reqs.push('bind.select.multiple-initial-undefined');
	if (p.init == null || p.steps.some((s) => 'assign' in s && s.assign == null)) reqs.push('bind.select.multiple-nullish');
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The steps: an assignment by the program (the button) or a selection by the user followed by
 *  \`change\`. */
const steps = ${JSON.stringify(p.steps.map((s) => ('assign' in s ? { assign: s.assign === undefined ? { undefined: true } : s.assign } : s)))};

/** The bound value (as \`JSON.stringify\` shows it) and the selected options after the setup and
 *  after each step, as the model computes them (SvelteRender/BindEventsExtBindings.lean, \`setupA\`,
 *  \`selectMultiple\`, \`step\`). */
const expected = ${JSON.stringify(expected)};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`bind:value of a select multiple keeps the selection and the bound Array synchronized; a nullish value keeps the selection, and an undefined initial value takes the initially selected options, as the model computes it (generated from the Lean model, seed ${id}; only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		const [select] = target.querySelectorAll('select');
		const check = (i) => {
			assert.equal(output.textContent, expected[i].value, 'bound value at step ' + i);
			assert.deepEqual([...select.options].map((o) => o.selected), expected[i].elem, 'selection at step ' + i);
		};
		flushSync();
		await tick();
		check(0);
		for (let i = 0; i < steps.length; i++) {
			const s = steps[i];
			if ('assign' in s) button.click();
			else {
				s.user.forEach((b, k) => (select.options[k].selected = b));
				select.dispatchEvent(new window.Event('change', { bubbles: true }));
			}
			flushSync();
			await tick();
			check(i + 1);
		}
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ reset */

const RESET_INIT = { text: 'init', number: 3, checkbox: null, radio: 'a', checkboxes: ['a'] };

function genReset(r) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const kinds = ['text', 'number', 'checkbox', 'radio', 'checkboxes'].filter(() => r() < 0.7);
	if (!kinds.length) kinds.push('text');
	// shuffle
	for (let i = kinds.length - 1; i > 0; i--) {
		const j = int(i + 1);
		[kinds[i], kinds[j]] = [kinds[j], kinds[i]];
	}
	const ctrls = kinds.map((kind, i) => {
		const c = { kind, name: `v${i}` };
		if (kind === 'text') c.dv = pick(['d', '', 'hello']);
		if (kind === 'number') c.dv = pick(['5', '', '0']);
		if (kind === 'checkbox') c.dc = r() < 0.5;
		return c;
	});
	return { ctrls, prevented: r() < 0.3 };
}

function resetInit(c) {
	return c.kind === 'checkbox' ? !c.dc : RESET_INIT[c.kind];
}

function resetSource(p) {
	const lines = ['<script>'];
	for (const c of p.ctrls) lines.push(`\tlet ${c.name} = $state(${lit(resetInit(c))});`);
	lines.push('</script>');
	lines.push('');
	lines.push(p.prevented ? '<form onreset={(e) => e.preventDefault()}>' : '<form>');
	for (const c of p.ctrls) {
		if (c.kind === 'text') lines.push(`\t<input bind:value={${c.name}} defaultValue=${JSON.stringify(c.dv)} />`);
		if (c.kind === 'number') lines.push(`\t<input type="number" bind:value={${c.name}} defaultValue=${JSON.stringify(c.dv)} />`);
		if (c.kind === 'checkbox') lines.push(`\t<input type="checkbox" bind:checked={${c.name}} defaultChecked={${c.dc}} />`);
		if (c.kind === 'radio') lines.push(`\t<input type="radio" bind:group={${c.name}} value="a" /><input type="radio" bind:group={${c.name}} value="b" />`);
		if (c.kind === 'checkboxes') lines.push(`\t<input type="checkbox" bind:group={${c.name}} value="a" /><input type="checkbox" bind:group={${c.name}} value="b" />`);
	}
	lines.push('</form>');
	lines.push(`<output>{JSON.stringify([${p.ctrls.map((c) => c.name).join(', ')}])}</output>`);
	return lines.join('\n') + '\n';
}

function resetInput(p) {
	const form = [];
	for (const c of p.ctrls) {
		if (c.kind === 'text') form.push([{ kind: 'text', dv: c.dv }]);
		if (c.kind === 'number') form.push([{ kind: 'number', dv: c.dv }]);
		if (c.kind === 'checkbox') form.push([{ kind: 'checkbox', dc: c.dc }]);
		if (c.kind === 'radio') form.push([{ kind: 'radio' }], [{ kind: 'radio' }]);
		if (c.kind === 'checkboxes') form.push([{ kind: 'checkboxes' }], [{ kind: 'checkboxes' }]);
	}
	return { family: 'reset', form, prevented: p.prevented };
}

function resetTest(p, res, id) {
	// the assignments, in the order of the form's elements, mapped to the bound variables
	const owners = p.ctrls.flatMap((c) => (c.kind === 'radio' || c.kind === 'checkboxes' ? [c, c] : [c]));
	const vals = p.ctrls.map(resetInit);
	if (res.length) res.forEach((v, i) => (vals[p.ctrls.indexOf(owners[i])] = v));
	const reqs = ['bind.form-reset.canceled'];
	if (!p.prevented) {
		for (const c of p.ctrls) {
			if (c.kind === 'text' || c.kind === 'number') reqs.push('bind.value.form-reset');
			if (c.kind === 'checkbox') reqs.push('bind.checked.form-reset');
			if (c.kind === 'radio' || c.kind === 'checkboxes') reqs.push('bind.group.form-reset');
		}
	}
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The bound values after the form is reset${p.prevented ? ' (the reset event is canceled)' : ''}: the
 *  assignments of the reset handlers, in the order of the form's elements, as the model computes
 *  them (SvelteRender/BindEventsExtBindings.lean, \`resetRun\`: ${JSON.stringify(res)}). */
const expected = ${JSON.stringify(JSON.stringify(vals))};

export default defineTest({
	spec: ${JSON.stringify([...new Set(reqs)])},
	description: ${JSON.stringify(`${p.prevented ? 'A canceled form reset assigns nothing' : 'A form reset makes the bindings of the form assign the reset values'} (generated from the Lean model, seed ${id}; only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick }) {
		flushSync();
		const [form] = target.querySelectorAll('form');
		const [output] = target.querySelectorAll('output');
		form.reset();
		await Promise.resolve();
		await tick();
		flushSync();
		assert.equal(output.textContent, expected, 'bound values after the reset');
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ resync */

function genResync(r) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const mode = pick(['id', 'reject', 'upper']);
	const init = pick(['a', 'kept', '']);
	const steps = [];
	const n = 2 + int(3);
	for (let k = 0; k < n; k++) {
		if (r() < 0.65) steps.push({ user: pick(['abc', 'Hi', '', 'x y', 'kept']) }, 'tick');
		else steps.push({ assign: pick(['Q', 'zz', 'ABC', 'a']) });
	}
	return { mode, init, steps };
}

function resyncSource(p) {
	const setter = { id: '(v) => { value = v; }', reject: '() => {}', upper: "(v) => { value = typeof v === 'string' ? v.toUpperCase() : v; }" }[p.mode];
	const assigns = p.steps.filter((s) => s.assign !== undefined).map((s) => `\t\t() => { value = ${JSON.stringify(s.assign)}; },`);
	return `<script>
	let value = $state(${JSON.stringify(p.init)});
	// the setter of the function binding ${{ id: 'keeps', reject: 'rejects', upper: 'upper-cases' }[p.mode]} the value
	const set = ${setter};
	const steps = [
${assigns.join('\n')}
	];
	let step = 0;
</script>

<input bind:value={() => value, set} />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value)}</output>
`;
}

function resyncTest(p, res, id) {
	const expected = res.map((x) => ({ value: show(x.value), elem: x.elem }));
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The steps: an assignment by the program (the button), an edit by the user followed by \`input\`,
 *  or the next tick. */
const steps = ${JSON.stringify(p.steps)};

/** The bound value (as \`JSON.stringify\` shows it) and the value property after the setup and
 *  after each step, as the model computes them (SvelteRender/BindEventsExtBindings.lean,
 *  \`stepT\`). */
const expected = ${JSON.stringify(expected)};

export default defineTest({
	spec: ['bind.value.resync', 'bind.runtime.function', 'bind.value.input-event'],
	description: ${JSON.stringify(`A function binding whose setter ${{ id: 'keeps', reject: 'rejects', upper: 'upper-cases' }[p.mode]} the typed value: the input shows what the binding effect gives at once and the getter's value after the next tick, as the model computes it (generated from the Lean model, seed ${id}; only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		const [input] = target.querySelectorAll('input');
		const check = (i) => {
			assert.equal(output.textContent, expected[i].value, 'bound value at step ' + i);
			assert.equal(input.value, expected[i].elem, 'value property at step ' + i);
		};
		flushSync();
		await tick();
		check(0);
		for (let i = 0; i < steps.length; i++) {
			const s = steps[i];
			if (s === 'tick') {
				await tick();
				await new Promise((resolve) => setTimeout(resolve, 0));
				flushSync();
			} else if ('assign' in s) {
				button.click();
				flushSync();
			} else {
				input.value = s.user;
				input.dispatchEvent(new window.Event('input', { bubbles: true }));
				flushSync();
			}
			check(i + 1);
		}
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ server */

const SERVER_KINDS = ['input', 'input-default', 'textarea', 'select', 'select-multiple', 'select-default', 'checked', 'checked-default', 'group-checkbox', 'group-radio', 'open', 'textContent', 'innerHTML', 'omitted'];
const OMITTED = [
	['indeterminate', '<input type="checkbox" bind:indeterminate={value} />', 'input', ['type']],
	['files', '<input type="file" bind:files={value} />', 'input', ['type']],
	['clientWidth', '<div bind:clientWidth={value}></div>', 'div', []],
	['paused', '<video bind:paused={value}></video>', 'video', []],
	['volume', '<video bind:volume={value}></video>', 'video', []],
	['focused', '<input bind:focused={value} />', 'input', []]
];

function genServer(r, k) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const kind = SERVER_KINDS[k % SERVER_KINDS.length];
	const scalar = () => pick(['x', '', 5, 0, null, undefined, true, '<b>&</b>']);
	const p = { kind };
	switch (kind) {
		case 'input':
		case 'textarea':
		case 'textContent':
			p.value = scalar();
			break;
		case 'input-default':
			p.value = pick([null, undefined, 'x', '']);
			p.dv = pick(['d', 'a b']);
			break;
		case 'innerHTML':
			p.value = pick(['<b>x</b>', '', null, 'plain', 0]);
			break;
		case 'select':
			p.options = ['a', 'b', 'c'];
			p.value = pick(['a', 'b', 'c', 'z', null, undefined]);
			break;
		case 'select-multiple':
			p.options = ['a', 'b', 'c'];
			p.value = pick([['a'], ['b', 'c'], [], null, ['z']]);
			break;
		case 'select-default':
			// only undefined takes the defaultValue (bind.server.select), null does not
			p.options = ['a', 'b', 'c'];
			p.dv = 'b';
			p.value = pick([null, undefined, 'a', null]);
			break;
		case 'checked':
		case 'open':
			p.value = pick([true, false, 1, 0, '', 'y', null, undefined]);
			break;
		case 'checked-default':
			p.value = pick([null, undefined, true, false]);
			p.dc = r() < 0.5;
			break;
		case 'group-checkbox':
			p.value = pick([['a'], ['b'], [], null, undefined, ['a', 'b']]);
			p.member = pick(['a', 'b']);
			break;
		case 'group-radio':
			p.value = pick(['a', 'b', null, undefined]);
			p.member = pick(['a', 'b']);
			break;
		case 'omitted':
			p.omitted = OMITTED[int(OMITTED.length)];
			p.value = pick([true, 5, 'x', null]);
			break;
	}
	return p;
}

/** The source, the binding name, the bound tag, the static attributes, the static content and
 *  the element of the model. */
function serverShape(p) {
	const v = '{value}';
	switch (p.kind) {
		case 'input':
			return { name: 'value', src: `<input bind:value=${v} />`, tag: 'input', statics: [], el: { tag: 'input' } };
		case 'input-default':
			return { name: 'value', src: `<input bind:value=${v} defaultValue=${JSON.stringify(p.dv)} />`, tag: 'input', statics: null, el: { tag: 'input', defaultValue: p.dv } };
		case 'textarea':
			return { name: 'value', src: `<textarea bind:value=${v}></textarea>`, tag: 'textarea', statics: [], content: '', el: { tag: 'textarea' } };
		case 'select':
		case 'select-multiple': {
			const m = p.kind === 'select-multiple';
			const opts = p.options.map((o) => `<option value="${o}">${o}</option>`).join('');
			return { name: 'value', src: `<select${m ? ' multiple' : ''} bind:value=${v}>${opts}</select>`, tag: 'select', statics: m ? ['multiple'] : [], el: { tag: 'select', multiple: m, options: p.options } };
		}
		case 'select-default': {
			const opts = p.options.map((o) => `<option value="${o}">${o}</option>`).join('');
			return { name: 'value', src: `<select bind:value=${v} defaultValue=${JSON.stringify(p.dv)}>${opts}</select>`, tag: 'select', statics: null, el: { tag: 'select', multiple: false, options: p.options, defaultValue: p.dv } };
		}
		case 'checked':
			return { name: 'checked', src: `<input type="checkbox" bind:checked=${v} />`, tag: 'input', statics: ['type'], el: { tag: 'input', type: 'checkbox' } };
		case 'checked-default':
			return { name: 'checked', src: `<input type="checkbox" bind:checked=${v} defaultChecked={${p.dc}} />`, tag: 'input', statics: null, el: { tag: 'input', type: 'checkbox', defaultChecked: p.dc } };
		case 'group-checkbox':
		case 'group-radio': {
			const t = p.kind === 'group-checkbox' ? 'checkbox' : 'radio';
			return { name: 'group', src: `<input type="${t}" bind:group=${v} value="${p.member}" />`, tag: 'input', statics: ['type', 'value'], el: { tag: 'input', type: t, value: p.member } };
		}
		case 'open':
			return { name: 'open', src: `<details bind:open=${v}><summary>s</summary></details>`, tag: 'details', statics: [], content: null, el: { tag: 'details' } };
		case 'textContent':
			return { name: 'textContent', src: `<div contenteditable="true" bind:textContent=${v}></div>`, tag: 'div', statics: ['contenteditable'], content: '', el: { tag: 'div' } };
		case 'innerHTML':
			return { name: 'innerHTML', src: `<div contenteditable="true" bind:innerHTML=${v}></div>`, tag: 'div', statics: ['contenteditable'], content: '', el: { tag: 'div' } };
		case 'omitted': {
			const [name, src, tag, statics] = p.omitted;
			return { name, src, tag, statics, el: { tag, ...(statics.includes('type') ? { type: src.match(/type="(\w+)"/)[1] } : {}) } };
		}
	}
}

function serverReqs(p, sh) {
	const reqs = {
		value: { input: 'bind.server.value', textarea: 'bind.server.textarea', select: 'bind.server.select' }[sh.tag] ?? 'bind.server.value',
		checked: 'bind.server.checked',
		group: 'bind.server.group',
		open: 'bind.server.open',
		textContent: 'bind.server.content',
		innerHTML: 'bind.server.content'
	};
	const out = [reqs[sh.name] ?? 'bind.server.omitted'];
	if (p.kind === 'input-default') out.push('bind.server.default-value');
	if (p.kind === 'checked-default') out.push('bind.server.default-checked');
	if (p.kind === 'group-checkbox' && p.value == null) out.push('bind.server.group-nullish');
	return out;
}

function serverTest(p, res, id) {
	const sh = serverShape(p);
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** What the binding contributes to the server output, as the model computes it
 *  (SvelteRender/BindEventsExtServer.lean, \`serverBinding\`): attributes, the content that replaces
 *  the children (escaped or not), and the indices of the options rendered with \`selected\`. */
const expected = ${JSON.stringify(res)};
/** The attributes of the element that the source writes and the binding does not render (null:
 *  not checked, because a defaultValue or defaultChecked property is rendered by other rules). */
const statics = ${JSON.stringify(sh.statics)};

export default defineTest({
	spec: ${JSON.stringify(serverReqs(p, sh))},
	description: ${JSON.stringify(`The server output of bind:${sh.name} for the value ${lit(p.value)}, as the model computes it; the output is parsed, so the serialization of attributes and escapes is not asserted (generated from the Lean model, seed ${id})`)},
	kind: 'ssr',

	testServer({ html, assert }) {
		const template = document.createElement('template');
		template.innerHTML = html;
		const el = template.content.querySelector(${JSON.stringify(sh.tag)});
		assert.ok(el, html);
		for (const [name, value] of expected.attrs) assert.equal(el.getAttribute(name), value, 'attribute ' + name + ' in ' + html);
		for (const name of ['value', 'checked', 'open', 'selected']) {
			if (statics !== null && !statics.includes(name) && !expected.attrs.some((a) => a[0] === name)) assert.equal(el.hasAttribute(name), false, 'no attribute ' + name + ' in ' + html);
		}
		if (statics !== null) {
			const names = [...el.attributes].map((a) => a.name).sort();
			assert.deepEqual(names, [...new Set([...statics, ...expected.attrs.map((a) => a[0])])].sort(), 'attributes in ' + html);
		}${
			sh.content !== undefined && sh.content !== null
				? `
		if (expected.content === null) assert.equal(el.innerHTML, ${JSON.stringify(sh.content)}, 'children in ' + html);
		else if (expected.content.escaped) {
			assert.equal(el.children.length, 0, 'no element children in ' + html);
			assert.equal(el.textContent, expected.content.text, 'text in ' + html);
		} else assert.equal(el.innerHTML, expected.content.text, 'inner HTML in ' + html);`
				: ''
		}${
			sh.tag === 'select'
				? `
		assert.deepEqual([...el.querySelectorAll('option')].flatMap((o, i) => (o.hasAttribute('selected') ? [i] : [])), expected.selected, 'selected options in ' + html);`
				: ''
		}
	}
});
`
	);
}

function serverFiles(p) {
	const sh = serverShape(p);
	return { 'main.svelte': `<script>\n\tlet value = $state(${lit(p.value)});\n</script>\n\n${sh.src}\n` };
}

function serverInput(p) {
	const sh = serverShape(p);
	return { family: 'server', name: sh.name, value: jv(p.value), el: sh.el };
}

/* ------------------------------------------------------------------------------ ro */

// The read-only bindings of the event table (`roEvents`): where the property lives (`media`: a
// getter on the prototype of the element; `window`, `navigator`, `document`: an own getter that
// shadows the host's), the events after which the binding reads it and others, the values, and
// the requirements. Media elements are not destroyed: no requirement says whether a media binding
// assigns after its element is destroyed (BindProperty never removes its listeners, sec-bindproperty
// step 2). Bindings of `svelte:window` and `svelte:document` are destroyed with their component,
// after which events must not assign (svelte-window.bind.teardown, svelte-document.bind.teardown).
const RO = {
	duration: { kind: 'media', tag: 'video', events: ['durationchange', 'timeupdate', 'loadedmetadata'], values: [12, 0, 7, 30], reqs: ['bind.property.readonly', 'bind.media.event-table'] },
	seeking: { kind: 'media', tag: 'video', events: ['seeking', 'seeked', 'timeupdate'], values: [true, false], reqs: ['bind.media.event-table'] },
	ended: { kind: 'media', tag: 'video', events: ['ended', 'timeupdate', 'pause'], values: [true, false], reqs: ['bind.media.event-table'] },
	readyState: { kind: 'media', tag: 'video', events: ['loadedmetadata', 'canplay', 'waiting', 'emptied', 'progress'], values: [0, 1, 2, 3, 4], reqs: ['bind.media.event-table'] },
	videoWidth: { kind: 'media', tag: 'video', events: ['resize', 'loadedmetadata'], values: [0, 640, 320], reqs: ['bind.property.readonly', 'bind.media.event-table'] },
	videoHeight: { kind: 'media', tag: 'video', events: ['resize', 'progress'], values: [0, 480, 240], reqs: ['bind.property.readonly', 'bind.media.event-table'] },
	naturalWidth: { kind: 'media', tag: 'img', events: ['load', 'error'], values: [0, 100, 50], reqs: ['bind.property.readonly', 'bind.natural-size'] },
	naturalHeight: { kind: 'media', tag: 'img', events: ['load', 'resize'], values: [0, 80, 40], reqs: ['bind.property.readonly', 'bind.natural-size'] },
	innerWidth: { kind: 'window', events: ['resize', 'scroll'], values: [1024, 800, 640], reqs: ['svelte-window.bind.inner-width', 'svelte-window.bind.teardown'] },
	innerHeight: { kind: 'window', events: ['resize', 'focus'], values: [768, 600], reqs: ['svelte-window.bind.inner-height', 'svelte-window.bind.teardown'] },
	outerWidth: { kind: 'window', events: ['resize', 'scroll'], values: [1100, 900], reqs: ['svelte-window.bind.outer-width', 'svelte-window.bind.teardown'] },
	outerHeight: { kind: 'window', events: ['resize', 'online'], values: [800, 700], reqs: ['svelte-window.bind.outer-height', 'svelte-window.bind.teardown'] },
	devicePixelRatio: { kind: 'window', events: ['resize', 'scroll'], values: [1, 2, 3], reqs: ['svelte-window.bind.device-pixel-ratio', 'svelte-window.bind.teardown'] },
	online: { kind: 'navigator', events: ['online', 'offline', 'resize'], values: [true, false], reqs: ['svelte-window.bind.online', 'svelte-window.bind.teardown'] },
	visibilityState: { kind: 'document', events: ['visibilitychange', 'focusin'], values: ['visible', 'hidden'], reqs: ['svelte-document.bind.visibility-state', 'svelte-document.bind.readonly', 'svelte-document.bind.teardown'] },
	fullscreenElement: { kind: 'document', events: ['fullscreenchange', 'visibilitychange'], values: [null, 'first', 'second'], reqs: ['svelte-document.bind.fullscreen-element', 'svelte-document.bind.readonly', 'svelte-document.bind.teardown'] },
	pointerLockElement: { kind: 'document', events: ['pointerlockchange', 'fullscreenchange'], values: [null, 'first'], reqs: ['svelte-document.bind.pointer-lock-element', 'svelte-document.bind.readonly', 'svelte-document.bind.teardown'] },
	activeElement: { kind: 'document', events: ['focusin', 'focusout', 'focusout'], values: ['body', 'first', 'second'], reqs: ['svelte-document.bind.active-element', 'svelte-document.bind.readonly', 'svelte-document.bind.teardown'] }
};

function genRO(r, k) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const names = Object.keys(RO);
	const name = names[k % names.length];
	const t = RO[name];
	const initial = pick(t.values);
	const steps = [];
	const n = 3 + int(4);
	const host = () => {
		const ev = pick(t.events);
		const st = { host: pick(t.values), ev };
		if (ev === 'focusout') st.relNull = r() < 0.5;
		return st;
	};
	for (let i = 0; i < n; i++) {
		const x = r();
		if (x < 0.55) steps.push(host());
		else if (x < 0.7) steps.push({ host: pick(t.values) });
		else steps.push({ assign: pick(['mine', 99]) });
	}
	if (t.kind !== 'media') steps.push({ destroy: true }, { host: pick(t.values), ev: t.events[0] });
	return { name, initial, steps, ...t };
}

/** The object whose property the binding reads, as an expression of the test. */
function roHolder(p) {
	return { media: `window.${p.tag === 'img' ? 'HTMLImageElement' : 'HTMLVideoElement'}.prototype`, window: 'window', navigator: 'window.navigator', document: 'document' }[p.kind];
}
/** The property that the binding reads. */
const roProp = (p) => (p.kind === 'navigator' ? 'onLine' : p.name);

function roFiles(p) {
	const assigns = p.steps.filter((s) => 'assign' in s).map((s) => `\t\t() => { value = ${JSON.stringify(s.assign)}; },`);
	const setter = '(v) => { P.sets.push(v); P.set(v); }';
	const install = `	// the ${roProp(p)} property is read through a getter installed here, so that it has its initial
	// value when the binding is set up; the test restores it
	const holder = ${roHolder(p)};
	const P = (globalThis.__ro = { sets: [], prop: ${JSON.stringify(p.initial)}, holder, saved: Object.getOwnPropertyDescriptor(holder, ${JSON.stringify(roProp(p))}) });
	Object.defineProperty(holder, ${JSON.stringify(roProp(p))}, { configurable: true, get: () => P.prop });`;
	const files = {};
	let inner;
	if (p.kind === 'media') {
		inner = `{#if show}<${p.tag} bind:${p.name}={null, ${setter}}${p.tag === 'img' ? ' />' : `></${p.tag}>`}{/if}`;
	} else {
		files['Bound.svelte'] = `<script>
	const P = globalThis.__ro;
</script>

<svelte:${p.kind === 'document' ? 'document' : 'window'} bind:${p.name}={null, ${setter}} />
`;
		inner = `{#if show}<Bound />{/if}`;
	}
	files['main.svelte'] = `<script>
${p.kind === 'media' ? '' : "\timport Bound from './Bound.svelte';\n"}${install}
	let value = $state('unset');
	P.set = (v) => (value = v);
	let show = $state(true);
	const steps = [
${assigns.join('\n')}
	];
	let step = 0;
</script>

${inner}
<button onclick={() => steps[step++]()}>next</button>
<button onclick={() => (show = false)}>destroy</button>
<output>{JSON.stringify(value)}</output>
`;
	return files;
}

function roTest(p, res, id) {
	const target = { media: `target.querySelector(${JSON.stringify(p.tag)})`, window: 'window', navigator: 'window', document: 'document' }[p.kind];
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The initial property and the steps: a change of the property, with or without an event (for
 *  \`focusout\`, whether its \`relatedTarget\` is null), an assignment of the bound value by the
 *  program (the button), the destruction of the binding. */
const initial = ${JSON.stringify(p.initial)};
const steps = ${JSON.stringify(p.steps)};

/** The values the binding assigns, in order, the bound value and the property at the end, as the
 *  model computes them (SvelteRender/BindEventsExtBindings.lean, \`roRun\`, \`roByName\`). */
const expected = ${JSON.stringify(res)};

export default defineTest({
	spec: ${JSON.stringify(['bind.readonly.initial', 'bind.readonly.not-written', 'bind.runtime.function-readonly', ...p.reqs])},
	description: ${JSON.stringify(`bind:${p.name} assigns the property when it is set up and after each of its events, and never writes it${p.kind === 'media' ? '' : ', until its component is destroyed'}, as the model computes it (generated from the Lean model, seed ${id}; only the client mode runs, the property being a getter installed by the test)`)},
	kind: 'runtime',
	modes: ['client'],

	async test({ target, assert, flushSync }) {
		const P = globalThis.__ro;
		try {
			flushSync();
			const [next, destroy] = target.querySelectorAll('button');
			const [output] = target.querySelectorAll('output');
			const el = ${target};
			let bound = output.textContent;
			for (const s of steps) {
				if ('host' in s) {
					P.prop = s.host;
					if (s.ev === 'focusout') el.dispatchEvent(new window.FocusEvent('focusout', { relatedTarget: s.relNull ? null : document.body }));
					else if (s.ev) el.dispatchEvent(new window.Event(s.ev));
				} else if ('assign' in s) next.click();
				else destroy.click();
				flushSync();
				bound = output.textContent;
			}
			assert.deepEqual(P.sets, expected.sets, 'the values assigned by the binding');
			assert.equal(bound, JSON.stringify(expected.bound), 'bound value');
			assert.deepEqual(P.holder[${JSON.stringify(roProp(p))}], expected.prop, 'property (never written by the binding)');
		} finally {
			if (P.saved) Object.defineProperty(P.holder, ${JSON.stringify(roProp(p))}, P.saved);
			else delete P.holder[${JSON.stringify(roProp(p))}];
			delete globalThis.__ro;
		}
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ scroll */

// `bind:scrollY` of `svelte:window`: `scroll` events with a new position, and assignments of the
// bound value, each made 550 ms after the previous activity, beyond the 500 ms bound of
// svelte-window.bind.scroll-write, so that an implementation may not ignore them.
function genScroll(r) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const pos = pick([0, 40, 120]);
	const steps = [];
	const n = 2 + int(3);
	let last = pos;
	for (let i = 0; i < n; i++) {
		const x = r();
		if (x < 0.3) {
			last = pick([10, 80, 200]);
			steps.push({ scroll: last });
		} else if (x < 0.45) steps.push({ assign: last }); // unchanged after the last read
		else if (x < 0.6) steps.push({ assign: null });
		else {
			// a new number, assigned once more without a change half of the time
			const v = pick([25, 300, 600]);
			steps.push({ assign: v });
			if (r() < 0.5) steps.push({ assign: v });
		}
	}
	return { pos, steps };
}

/** The inputs of the model: times in milliseconds; an assignment is made 550 ms after the previous
 *  step, a scroll event 10 ms after it; the reference's busy period is 100 ms. */
function scrollInput(p) {
	let t = 0;
	const steps = p.steps.map((s) => {
		t += 'scroll' in s ? 10 : 550;
		return 'scroll' in s ? { scroll: s.scroll, t } : { assign: s.assign, t };
	});
	return { family: 'scroll', busy: 100, pos: p.pos, t0: 0, steps };
}

const SCROLL_SPY = `// Replaces \`scrollTo\` and \`scroll\` on both the global object and \`window\` (in the conformance
// environment they are different objects) with spies that log \`scrollTo <x> <y>\`. Returns a
// function that restores the originals.
export function spy_scroll() {
	const targets = [...new Set([globalThis, globalThis.window].filter(Boolean))];
	const restore = [];
	for (const target of targets) {
		for (const name of ['scrollTo', 'scroll']) {
			const own = Object.getOwnPropertyDescriptor(target, name);
			target[name] = (a, b) => {
				const w = globalThis.window;
				const [x, y] = a !== null && typeof a === 'object' ? [a.left ?? w.scrollX, a.top ?? w.scrollY] : [a, b];
				console.log('scrollTo ' + x + ' ' + y);
			};
			restore.push(() => {
				if (own) Object.defineProperty(target, name, own);
				else delete target[name];
			});
		}
	}
	return () => restore.forEach((f) => f());
}

// In a browser, \`addEventListener\` and \`removeEventListener\` are globals (inherited by the global
// object); the conformance environment exposes only the own properties of the jsdom window.
if (typeof globalThis.addEventListener !== 'function') {
	globalThis.addEventListener = (...args) => window.addEventListener(...args);
	globalThis.removeEventListener = (...args) => window.removeEventListener(...args);
}
`;

function scrollFiles(p) {
	const assigns = p.steps.filter((s) => 'assign' in s);
	return {
		'scroll-spy.js': SCROLL_SPY,
		'main.svelte': `<script>
	import { spy_scroll } from './scroll-spy.js';
	// window.scrollY is a getter installed here, with the initial position; the test restores it
	const P = (globalThis.__scroll = { pos: ${p.pos}, saved: Object.getOwnPropertyDescriptor(window, 'scrollY') });
	Object.defineProperty(window, 'scrollY', { configurable: true, get: () => P.pos });
	let y = $state(${JSON.stringify(p.pos === 0 ? 5 : 0)});
	$effect(() => spy_scroll());
	const steps = [
${assigns.map((s) => `\t\t() => { y = ${JSON.stringify(s.assign)}; },`).join('\n')}
	];
	let step = 0;
</script>

<svelte:window bind:scrollY={y} />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(y)}</output>
`
	};
}

function scrollTest(p, res, id) {
	const waits = p.steps.filter((s) => 'assign' in s).length;
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The initial position and the steps: a \`scroll\` event with a new position, or an assignment of
 *  the bound value made 550 ms after the previous step. */
const steps = ${JSON.stringify(p.steps)};

/** The positions the binding scrolls to and the bound value at the end, as the model computes them
 *  (SvelteRender/BindEventsExtBindings.lean, \`scrollSetup\`, \`scrollStep\`). */
const expected = ${JSON.stringify(res)};

export default defineTest({
	spec: ['svelte-window.bind.scroll-initial', 'svelte-window.bind.scroll-event', 'svelte-window.bind.scroll-write', 'state.equality.strict'],
	description: ${JSON.stringify(`bind:scrollY of svelte:window takes the initial position without scrolling, follows scroll events, and scrolls for an assignment that changes the bound value to a number, not for one to null or to the same value, as the model computes it (generated from the Lean model, seed ${id}; only the client mode runs, the position being a getter installed by the test)`)},
	kind: 'runtime',
	modes: ['client'],
	timeout: ${1000 + 600 * waits},

	async test({ target, assert, flushSync, logs }) {
		const P = globalThis.__scroll;
		const wait = () => new Promise((f) => setTimeout(f, 550));
		try {
			flushSync();
			const [next] = target.querySelectorAll('button');
			const [output] = target.querySelectorAll('output');
			for (const s of steps) {
				if ('scroll' in s) {
					await new Promise((f) => setTimeout(f, 10));
					P.pos = s.scroll;
					window.dispatchEvent(new window.Event('scroll'));
				} else {
					await wait();
					next.click();
				}
				flushSync();
			}
			assert.deepEqual(logs.filter((l) => String(l).startsWith('scrollTo')), expected.scrolls.map((n) => 'scrollTo ' + window.scrollX + ' ' + n), 'scrolls');
			assert.equal(output.textContent, JSON.stringify(expected.bound), 'bound value');
		} finally {
			if (P.saved) Object.defineProperty(window, 'scrollY', P.saved);
			else delete window.scrollY;
			delete globalThis.__scroll;
		}
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ ws */

// the containers of the fragment: its element, whether single spaces are removable
// (sec-cleanfragmentnodes step 4), whether white space is preserved (`pre`), the element of an
// "other" node, and the requirements
const WS_CONTAINERS = {
	p: { open: '<p>', close: '</p>', removable: false, pre: false, other: (k) => `<b>${k}</b>`, reqs: [] },
	svg: { open: '<svg>', close: '</svg>', removable: true, pre: false, other: (k) => `<g>${k}</g>`, reqs: ['markup.whitespace.removable'] },
	svgText: { open: '<svg><text>', close: '</text></svg>', removable: false, pre: false, other: (k) => `<tspan>${k}</tspan>`, reqs: ['markup.whitespace.svg-text'] },
	pre: { open: '<pre>', close: '</pre>', removable: false, pre: true, other: (k) => `<b>${k}</b>`, reqs: ['markup.whitespace.pre', 'markup.whitespace.pre-newline'] }
};
const WS_TEXTS = [' ', '  ', '\n', ' \n\t ', 'a', ' a ', 'b  c', '\u00a0', ' \u00a0 ', 'x\n', '\ty'];

function genWs(r, k) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const container = Object.keys(WS_CONTAINERS)[k % 4];
	const c = WS_CONTAINERS[container];
	const nodes = [];
	const n = 2 + int(6);
	for (let i = 0; i < n; i++) {
		const x = r();
		if (x < 0.5) {
			let t = pick(WS_TEXTS);
			// in pre, a line feed at the start of the content is dropped by the HTML parser
			// (markup.whitespace.pre-newline); only the text node that is exactly a line feed is used
			if (c.pre && t.startsWith('\n')) t = i === 0 ? '\n' : 'z' + t;
			// adjacent text nodes are one text node in the source
			if (nodes.length && 'text' in Object(nodes[nodes.length - 1])) nodes.push(c.pre ? 'expr' : 'comment');
			nodes.push({ text: t });
		} else if (x < 0.7) nodes.push('expr');
		else if (x < 0.9 || c.pre) nodes.push({ other: i });
		else nodes.push('comment');
	}
	return { container, nodes };
}

function wsSource(p) {
	const c = WS_CONTAINERS[p.container];
	const body = p.nodes
		.map((n) => (n === 'expr' ? "{' E '}" : n === 'comment' ? '<!--c-->' : 'text' in n ? n.text.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/\u00a0/g, '&nbsp;').replace(/\{/g, '&#123;') : c.other(n.other)))
		.join('');
	return `<div id="w">${c.open}${body}${c.close}</div>\n`;
}

function wsTest(p, res, id) {
	const c = WS_CONTAINERS[p.container];
	const text = res.map((n) => (n === 'expr' ? ' E ' : 'text' in n ? n.text : String(n.other))).join('');
	const reqs = ['markup.whitespace.trim-edges', 'markup.whitespace.interior', 'markup.whitespace.nbsp', 'markup.whitespace.server', ...(c.pre ? [] : ['markup.whitespace.collapse-between']), ...c.reqs];
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The nodes of the fragment and the text content of the container after white space processing,
 *  as the model computes it (SvelteRender/BindEventsExtMarkup.lean, \`clean\`); an expression tag
 *  is \`{' E '}\` and another node contains its number. */
const nodes = ${JSON.stringify(p.nodes)};
const expected = ${JSON.stringify(text)};

export default defineTest({
	spec: ${JSON.stringify([...new Set(reqs)])},
	description: ${JSON.stringify(`White space processing of a ${p.container} fragment: the text content of the container, on the client, after hydration and parsed from the server output, as the model computes it (generated from the Lean model, seed ${id})`)},
	kind: 'runtime',

	test({ target, assert }) {
		assert.equal(target.querySelector('#w').textContent, expected, 'text content for ' + JSON.stringify(nodes));
	},

	testServer({ html, assert }) {
		const template = document.createElement('template');
		template.innerHTML = html;
		assert.equal(template.content.querySelector('#w').textContent, expected, 'text content parsed from ' + JSON.stringify(html));
	}
});
`
	);
}

function wsInput(p) {
	const c = WS_CONTAINERS[p.container];
	return { family: 'ws', ctx: { preserved: c.pre, preserveComments: false, removable: c.removable, parentPre: c.pre }, nodes: p.nodes };
}

/* ------------------------------------------------------------------------------ ns */

const NS_URI = { html: 'http://www.w3.org/1999/xhtml', svg: 'http://www.w3.org/2000/svg', mathml: 'http://www.w3.org/1998/Math/MathML' };
const NS_POOLS = {
	html: ['div', 'span', 'p', 'rect', 'mrow', 'svg', 'math'],
	svg: ['rect', 'circle', 'g', 'text', 'svg'],
	mathml: ['mrow', 'mfrac', 'msup', 'math'],
	mixed: ['rect', 'g', 'div', 'span']
};
// children that the HTML parser keeps inside their parent (sec-namespace-foreign-breakout)
const NS_CHILDREN = {
	html: ['div', 'span', 'rect', 'svg', 'math', 'mrow'],
	svg: ['rect', 'circle', 'g', 'math', 'svg'],
	foreignObject: ['div', 'span', 'rect', 'svg'],
	mathml: ['mrow', 'mfrac', 'msup', 'svg', 'math']
};
const SVG_NAMES = new Set(['rect', 'circle', 'g', 'text', 'svg', 'foreignObject']);
const MATH_NAMES = new Set(['mrow', 'mfrac', 'msup', 'math', 'mi']);

function genNs(r) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const flavor = pick(Object.keys(NS_POOLS));
	let next = 0;
	const mkChildren = (parent) => {
		const kind = parent === 'foreignObject' ? 'foreignObject' : SVG_NAMES.has(parent) && parent !== 'text' ? 'svg' : MATH_NAMES.has(parent) ? 'mathml' : 'html';
		// no children in SVG text elements (white space processing differs there) and in
		// integration points
		if (parent === 'text') return [];
		const out = [];
		const n = int(3);
		for (let i = 0; i < n; i++) out.push({ id: next++, name: pick(NS_CHILDREN[kind]) });
		return out;
	};
	const roots = [];
	const n = 2 + int(2);
	for (let i = 0; i < n; i++) {
		const x = r();
		// at most one text node, so that every test has elements to check
		if (x < 0.15 && !roots.some((n) => 'text' in n)) roots.push({ text: pick(['  ', 'x']) });
		else if (x < 0.3) {
			const names = [pick(NS_POOLS[flavor]), pick(NS_POOLS[flavor])].slice(0, 1 + int(2));
			roots.push({ block: names.map((name) => ({ id: next++, name, children: [] })) });
		} else {
			const name = flavor === 'svg' && r() < 0.2 ? 'foreignObject' : pick(NS_POOLS[flavor]);
			const el = { id: next++, name, children: [] };
			// an element with an SVG or MathML name that may be created in the HTML namespace (at
			// the root of an HTML fragment) gets no children: ChildNamespace classifies it by its
			// name, which disagrees with the HTML parser (see the report of this model)
			const own = flavor === 'svg' || flavor === 'mathml' || name === 'svg' || name === 'math' || !(SVG_NAMES.has(name) || MATH_NAMES.has(name));
			if (own) el.children = mkChildren(name);
			roots.push(el);
		}
	}
	while (roots.filter((n) => !('text' in n)).length < 2) roots.push({ id: next++, name: pick(NS_POOLS[flavor]), children: [] });
	return { roots };
}

function nsSource(p) {
	const el = (e) => `<${e.name} id="n${e.id}">${(e.children ?? []).map(el).join('')}</${e.name}>`;
	return (
		p.roots
			.map((n) => ('text' in n ? n.text : 'block' in n ? `{#if true}${n.block.map(el).join('')}{/if}` : el(n)))
			.join('') + '\n'
	);
}

/** The inputs of the model: the root fragment, the branch of each block, and the content of each
 *  element. */
function nsInputs(p) {
	const inputs = [];
	const order = [];
	const nodeJson = (n) => ('text' in n ? { text: n.text } : 'block' in n ? { block: n.block.map((e) => ({ elem: e.name })) } : { elem: n.name });
	const tops = p.roots.filter((n) => 'name' in n);
	inputs.push({ family: 'ns', inherited: 'html', parent: 'root', nodes: p.roots.map(nodeJson), encl: false, elements: tops.map((e) => e.name) });
	order.push(tops.map((e) => e.id));
	for (const n of p.roots) {
		if ('block' in n) {
			// the branch of a block at the root inherits the namespace of the root fragment; it is
			// filled in by the generator from the first result (`inherited: null`)
			inputs.push({ family: 'ns', inherited: null, parent: 'block', nodes: n.block.map((e) => ({ elem: e.name })), encl: false, elements: n.block.map((e) => e.name) });
			order.push(n.block.map((e) => e.id));
		}
		if ('name' in n && n.children.length) {
			inputs.push({ family: 'ns', inherited: 'html', parent: { regular: n.name }, nodes: n.children.map((e) => ({ elem: e.name })), encl: true, elements: n.children.map((e) => e.name) });
			order.push(n.children.map((e) => e.id));
		}
	}
	return { inputs, order };
}

function nsTest(p, results, order, id) {
	const expected = {};
	results.forEach((res, i) => order[i].forEach((eid, k) => (expected[`n${eid}`] = res.elements[k])));
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The namespace of each element, as the model computes it (SvelteRender/BindEventsExtMarkup.lean,
 *  \`inferNs\`, \`elementNs\`). */
const expected = ${JSON.stringify(expected)};
const uri = ${JSON.stringify(NS_URI)};

export default defineTest({
	spec: ['ns.element', 'ns.root-inferred', 'ns.svg-root-element', 'ns.nested-foreign', 'ns.children-svg', 'ns.children-mathml', 'ns.children-html', 'ns.foreign-object'],
	description: ${JSON.stringify(`The namespace in which each element is created, as the model infers it from the fragments (generated from the Lean model, seed ${id}; only the client mode runs, because the namespace after hydration of an element that the inference places in the SVG namespace without an enclosing svg element is implementation-defined)`)},
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert }) {
		for (const [id, ns] of Object.entries(expected)) {
			assert.equal(target.querySelector('#' + id).namespaceURI, uri[ns], 'namespace of ' + id);
		}
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ main */

const programs = [];
const half = Math.ceil(count / 2);
for (let i = 0; i < count; i++) {
	const id = `${seed}/xdispatch/${i}`;
	const p = genX(rng(hash(id)));
	const { inputs, elements } = xInputs(p);
	programs.push({ name: `xdispatch-${String(i).padStart(3, '0')}`, id, inputs, files: () => ({ 'main.svelte': xSource(p) }), test: (res) => xTest(p, res, elements, id) });
}
for (let i = 0; i < count; i++) {
	const id = `${seed}/hgroup/${i}`;
	const p = genHGroup(rng(hash(id)));
	programs.push({
		name: `hgroup-${String(i).padStart(3, '0')}`,
		id,
		inputs: [{ family: 'hgroup', checkbox: p.checkbox, values: p.values, bound: jv(p.bound), toggled: p.toggled }],
		files: () => hgroupFiles(p),
		test: (res) => hgroupTest(p, res[0], id)
	});
}
for (let i = 0; i < half; i++) {
	const id = `${seed}/selmulti/${i}`;
	const p = genSelMulti(rng(hash(id)));
	const steps = p.steps.map((s) => ('assign' in s ? { assign: jv(s.assign) } : s));
	programs.push({
		name: `selmulti-${String(i).padStart(3, '0')}`,
		id,
		inputs: [{ family: 'selmulti', options: p.options, selected: p.selected, init: jv(p.init), steps }],
		files: () => ({ 'main.svelte': selMultiSource(p) }),
		test: (res) => selMultiTest(p, res[0], id)
	});
}
for (let i = 0; i < half; i++) {
	const id = `${seed}/reset/${i}`;
	const p = genReset(rng(hash(id)));
	programs.push({ name: `reset-${String(i).padStart(3, '0')}`, id, inputs: [resetInput(p)], files: () => ({ 'main.svelte': resetSource(p) }), test: (res) => resetTest(p, res[0], id) });
}
for (let i = 0; i < half; i++) {
	const id = `${seed}/resync/${i}`;
	const p = genResync(rng(hash(id)));
	programs.push({ name: `resync-${String(i).padStart(3, '0')}`, id, inputs: [{ family: 'resync', mode: p.mode, init: p.init, steps: p.steps }], files: () => ({ 'main.svelte': resyncSource(p) }), test: (res) => resyncTest(p, res[0], id) });
}
for (let i = 0; i < Math.max(count, SERVER_KINDS.length); i++) {
	const id = `${seed}/server/${i}`;
	const p = genServer(rng(hash(id)), i);
	programs.push({ name: `server-${String(i).padStart(3, '0')}`, id, inputs: [serverInput(p)], files: () => serverFiles(p), test: (res) => serverTest(p, res[0], id) });
}
for (let i = 0; i < Math.max(half, Object.keys(RO).length); i++) {
	const id = `${seed}/ro/${i}`;
	const p = genRO(rng(hash(id)), i);
	programs.push({ name: `ro-${String(i).padStart(3, '0')}`, id, inputs: [{ family: 'ro', name: p.name, initial: p.initial, steps: p.steps }], files: () => roFiles(p), test: (res) => roTest(p, res[0], id) });
}
for (let i = 0; i < Math.max(6, Math.floor(count / 2)); i++) {
	const id = `${seed}/scroll/${i}`;
	const p = genScroll(rng(hash(id)));
	programs.push({ name: `scroll-${String(i).padStart(3, '0')}`, id, inputs: [scrollInput(p)], files: () => scrollFiles(p), test: (res) => scrollTest(p, res[0], id) });
}

for (let i = 0; i < count; i++) {
	const id = `${seed}/ws/${i}`;
	const p = genWs(rng(hash(id)), i);
	programs.push({ name: `ws-${String(i).padStart(3, '0')}`, id, inputs: [wsInput(p)], files: () => ({ 'main.svelte': wsSource(p) }), test: (res) => wsTest(p, res[0], id) });
}
// the namespace tests need the namespace of the root fragment before the branches of its blocks
const nsPrograms = [];
for (let i = 0; i < count; i++) {
	const id = `${seed}/ns/${i}`;
	const p = genNs(rng(hash(id)));
	const { inputs, order } = nsInputs(p);
	nsPrograms.push({ name: `ns-${String(i).padStart(3, '0')}`, id, p, inputs, order });
}
const nsRoots = runModel(nsPrograms.map((x) => x.inputs[0]));
nsPrograms.forEach((x, i) => {
	for (const input of x.inputs) if (input.inherited === null) input.inherited = nsRoots[i].ns;
	programs.push({ name: x.name, id: x.id, inputs: x.inputs, files: () => ({ 'main.svelte': nsSource(x.p) }), test: (res) => nsTest(x.p, res, x.order, x.id) });
});

const allInputs = programs.flatMap((p) => p.inputs);
const results = runModel(allInputs);
fs.rmSync(out, { recursive: true, force: true });
let at = 0;
for (const p of programs) {
	const res = results.slice(at, at + p.inputs.length);
	at += p.inputs.length;
	const dir = path.join(out, p.name);
	fs.mkdirSync(dir, { recursive: true });
	for (const [f, text] of Object.entries(p.files())) fs.writeFileSync(path.join(dir, f), text);
	fs.writeFileSync(path.join(dir, 'test.js'), p.test(res));
}
console.log(`wrote ${programs.length} tests to ${path.relative(root, out)}`);
