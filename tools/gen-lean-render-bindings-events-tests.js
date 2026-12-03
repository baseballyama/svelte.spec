#!/usr/bin/env node
// Generates conformance tests from the Lean models of bindings, events and element directives of
// SvelteRender (formal/lean/SvelteRender/BindEvents*.lean, spec/93-annex-d-formal/06-render.md,
// sec-annex-d-render-bindings-events).
//
//   node tools/gen-lean-render-bindings-events-tests.js [--count 20] [--seed 1] [--out DIR]
//
// Five families, each test checking only observable behavior (logged handler labels, bound
// values shown in an `<output>` element, element properties):
//
// * `dispatch-NNN`: a random tree of elements with `onclick` (delegated), `onclickcapture`
//   (managed, capture), native listeners added with `addEventListener` in attachments (bubble or
//   capture) and managed listeners added with `on` of `svelte/events` in attachments, some of
//   which stop propagation, and handlers on `svelte:window`, `svelte:document` and `svelte:body`.
//   For each element, a bubbling and a non-bubbling `click` is dispatched; the model
//   (`domDispatch`) computes the labels of the handlers that run, in order, along the event path
//   (the elements, the mount target, which is a delegation root, `body`, `html`, `document`, also
//   a delegation root, and `window`).
// * `bind-NNN`: one two-way binding (`bind:value` of a text or number input, `bind:checked`,
//   `bind:open`, `bind:textContent`, `bind:group` of radio buttons or checkboxes, `bind:value` of
//   a `select`) and steps that assign the bound value or change the element and dispatch the
//   binding's event; the model (`setup`, `step`) computes the bound value and the element after
//   each step.
// * `order-NNN`: a random tree of elements with `use:` actions and attach tags, `svelte:element`
//   and child components with an `$effect`, inside an `{#if}` block that is then closed; the model
//   computes the order of application (`applyOrder`) and of the teardowns (`destroyOrder`), and
//   every teardown checks that its element has been removed from the document.
// * `attach-NNN`: an attachment whose expression changes between functions, the same function and
//   null, whose functions read a state that is then changed, and whose element is then destroyed
//   (`attachRun`).
// * `action-NNN`: an action whose parameter changes between integers, Strings and objects
//   (`actionRun`).
// * `this-NNN`: elements in `{#if}` blocks that bind `bind:this` to one variable and are created
//   and destroyed one at a time (`thisRun`, `thisDestroy`).
// * `props-NNN`: a chain of components that bind a `$bindable` prop to the next one, the first
//   with a spread property of the same name before or after the binding, whose levels assign the
//   prop (`propChain`, `propValue`).
// * `hydrate-NNN`: `bind:value` of a text input or `bind:checked` of a checkbox, hydrated after a
//   component placed before the input changed it as a user would (`hydrateValue`,
//   `hydrateChecked`; on the client the input does not exist yet, so the client mode checks the
//   mount, `mountValue`, `mountChecked`).
//
// The model runs as `svelte-model bind-events` (formal/lean/.lake/build/bin/svelte-model), or
// through `lake env lean --run tools/lean-render-bindings-events-run.lean` when the executable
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
const count = Number(opt('count', 20));
const seed = Number(opt('seed', 1));
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-render-bindings-events')));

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
			hasCommand = execFileSync(exe, ['commands']).toString().includes('"bind-events"');
		} catch {
			hasCommand = false;
		}
	}
	let text;
	if (hasCommand) {
		text = '[' + inputs.map((i) => execFileSync(exe, ['bind-events'], { input: JSON.stringify(i) }).toString().trim()).join(',') + ']';
	} else {
		text = execFileSync('lake', ['env', 'lean', '--run', '../../tools/lean-render-bindings-events-run.lean'], {
			cwd: lean,
			input: JSON.stringify(inputs),
			maxBuffer: 1 << 26
		}).toString();
	}
	const res = JSON.parse(text);
	if (!Array.isArray(res)) throw new Error(`model error: ${text}`);
	for (const r of res) if (r && r.error) throw new Error(`model error: ${r.error}`);
	return res;
}

const HEADER =
	'// Generated by tools/gen-lean-render-bindings-events-tests.js from the Lean models of bindings,\n' +
	'// events and element directives (formal/lean/SvelteRender/BindEvents*.lean, Annex D.6).\n' +
	'// Do not edit: regenerate.\n';

/* ------------------------------------------------------------------------------ dispatch */

const TAGS = ['div', 'section', 'article', 'nav'];

function genDispatch(r) {
	const int = (n) => Math.floor(r() * n);
	let next = 0;
	const stop = () => r() < 0.2;
	const mk = (depth) => {
		const id = next++;
		const L = `e${id}`;
		const el = { id, tag: TAGS[int(TAGS.length)], children: [], onclick: null, capture: null, attach: [] };
		if (r() < 0.6) el.onclick = { label: L, stop: stop() };
		if (r() < 0.25) el.capture = { label: L + 'c', stop: stop() };
		const na = int(3);
		for (let k = 0; k < na; k++) {
			const kind = ['native', 'nativeCapture', 'managed'][int(3)];
			el.attach.push({ kind, label: `${L}${kind === 'native' ? 'n' : kind === 'nativeCapture' ? 'nc' : 'm'}${k}`, stop: stop() });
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
		if (r() < 0.6) ls.push({ capture: false, label: short, stop: false });
		if (r() < 0.3) ls.push({ capture: true, label: short + 'c', stop: stop() });
		special[name] = ls;
	}
	return { tops, special };
}

function dispatchSource(p) {
	const lines = [];
	lines.push('<script>');
	lines.push("\timport { on } from 'svelte/events';");
	lines.push('\t// a handler logs its label and may stop propagation');
	lines.push('\tconst H = (label, stop) => (e) => {');
	lines.push('\t\tconsole.log(label);');
	lines.push('\t\tif (stop) e.stopPropagation();');
	lines.push('\t};');
	lines.push('\t// a native listener, added with addEventListener');
	lines.push('\tconst native = (label, stop, capture) => (node) => {');
	lines.push('\t\tconst f = H(label, stop);');
	lines.push("\t\tnode.addEventListener('click', f, capture);");
	lines.push("\t\treturn () => node.removeEventListener('click', f, capture);");
	lines.push('\t};');
	lines.push('\t// a managed listener, added with `on` (sec-addmanagedlistener)');
	lines.push("\tconst managed = (label, stop) => (node) => on(node, 'click', H(label, stop));");
	lines.push('</script>');
	lines.push('');
	for (const name of ['window', 'document', 'body']) {
		const attrs = p.special[name].map((l) => `${l.capture ? 'onclickcapture' : 'onclick'}={H('${l.label}', ${l.stop})}`);
		if (attrs.length) lines.push(`<svelte:${name} ${attrs.join(' ')} />`);
	}
	const el = (e, ind) => {
		const attrs = [`id="e${e.id}"`];
		if (e.onclick) attrs.push(`onclick={H('${e.onclick.label}', ${e.onclick.stop})}`);
		if (e.capture) attrs.push(`onclickcapture={H('${e.capture.label}', ${e.capture.stop})}`);
		for (const a of e.attach) {
			if (a.kind === 'native') attrs.push(`{@attach native('${a.label}', ${a.stop}, false)}`);
			else if (a.kind === 'nativeCapture') attrs.push(`{@attach native('${a.label}', ${a.stop}, true)}`);
			else attrs.push(`{@attach managed('${a.label}', ${a.stop})}`);
		}
		const inner = e.children.map((c) => el(c, ind + '\t')).join('');
		return `${ind}<${e.tag} ${attrs.join(' ')}>${e.children.length ? '\n' + inner + ind : ''}</${e.tag}>\n`;
	};
	for (const t of p.tops) lines.push(el(t, '').trimEnd());
	return lines.join('\n') + '\n';
}

/** The listeners of an element of the program, in the order in which they are added: the managed
 *  listener of `onclickcapture` when the element is created, then the attachments in source order. */
function elementNode(e) {
	const listeners = [];
	if (e.capture) listeners.push(['managed', 'click', true, e.capture.label]);
	for (const a of e.attach) {
		if (a.kind === 'native') listeners.push(['native', 'click', false, a.label]);
		else if (a.kind === 'nativeCapture') listeners.push(['native', 'click', true, a.label]);
		else listeners.push(['managed', 'click', false, a.label]);
	}
	return { listeners, dels: e.onclick ? [['click', e.onclick.label]] : [] };
}

function dispatchInputs(p) {
	const stops = [];
	const all = [];
	const walk = (e, ancestors) => {
		all.push({ e, ancestors });
		if (e.onclick?.stop) stops.push(e.onclick.label);
		if (e.capture?.stop) stops.push(e.capture.label);
		for (const a of e.attach) if (a.stop) stops.push(a.label);
		for (const c of e.children) walk(c, [e, ...ancestors]);
	};
	for (const t of p.tops) walk(t, []);
	for (const name of ['window', 'document', 'body']) for (const l of p.special[name]) if (l.stop) stops.push(l.label);
	const spec = (name) => p.special[name].map((l) => ['managed', 'click', l.capture, l.label]);
	const inputs = [];
	for (const { e, ancestors } of all) {
		const pathNodes = [e, ...ancestors].map(elementNode);
		pathNodes.push({ listeners: [['root', 'click']], dels: [] }); // the mount target
		pathNodes.push({ listeners: spec('body'), dels: [] });
		pathNodes.push({ listeners: [], dels: [] }); // html
		pathNodes.push({ listeners: [...spec('document'), ['root', 'click']], dels: [], global: true });
		pathNodes.push({ listeners: spec('window'), dels: [], global: true });
		for (const bubbles of [true, false]) inputs.push({ family: 'dispatch', type: 'click', bubbles, stops, path: pathNodes });
	}
	return { inputs, elements: all.map((x) => x.e.id) };
}

function dispatchReqs(p) {
	const reqs = new Set(['event.delegate.path-order', 'event.delegate.bubbles-only']);
	let capture = false;
	let stops = false;
	let natives = false;
	let manageds = false;
	const walk = (e) => {
		if (e.capture) capture = true;
		if (e.onclick?.stop || e.capture?.stop || e.attach.some((a) => a.stop)) stops = true;
		if (e.attach.some((a) => a.kind === 'native')) natives = true;
		if (e.attach.some((a) => a.kind === 'nativeCapture')) capture = true;
		if (e.attach.some((a) => a.kind === 'managed')) manageds = true;
		e.children.forEach(walk);
	};
	p.tops.forEach(walk);
	if (capture) reqs.add('event.delegate.capture-first').add('event.attr.capture');
	if (stops) reqs.add('event.delegate.stop');
	if (natives) reqs.add('event.delegate.after-native');
	if (manageds) reqs.add('event.delegate.managed-boundary').add('event.delegate.same-node');
	if (Object.values(p.special).some((ls) => ls.length)) reqs.add('event.special.after-delegated');
	return [...reqs];
}

function dispatchTest(p, results, ids, id) {
	const expected = [];
	for (let k = 0; k < ids.length; k++) expected.push({ id: `e${ids[k]}`, bubbling: results[2 * k].log, nonBubbling: results[2 * k + 1].log });
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** For each element, the labels of the handlers that a bubbling and a non-bubbling click run, in
 *  order, as the model computes them (SvelteRender/BindEventsDispatch.lean, \`domDispatch\`). */
const expected = ${JSON.stringify(expected, null, '\t').replace(/\n/g, '\n')};

export default defineTest({
	spec: ${JSON.stringify(dispatchReqs(p))},
	description: ${JSON.stringify(`The handlers of a click run in the order of capture listeners, delegated handlers, native and managed listeners along the event path, as the model dispatches it (generated from the Lean model, seed ${id}; the server output is not modelled, so only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, logs, window }) {
		flushSync();
		for (const x of expected) {
			const el = target.querySelector('#' + x.id);
			let before = logs.length;
			el.dispatchEvent(new window.MouseEvent('click', { bubbles: true }));
			assert.deepEqual(logs.slice(before), x.bubbling, 'bubbling click on ' + x.id);
			before = logs.length;
			el.dispatchEvent(new window.MouseEvent('click', { bubbles: false }));
			assert.deepEqual(logs.slice(before), x.nonBubbling, 'non-bubbling click on ' + x.id);
		}
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ bindings */

const BIND_KINDS = ['text', 'number', 'checkbox', 'open', 'content', 'radio', 'checkboxes', 'select'];

function genBind(r, kindIndex) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const kind = BIND_KINDS[kindIndex % BIND_KINDS.length];
	const steps = [];
	const n = 3 + int(4);
	let p = { kind, steps };
	if (kind === 'text') {
		p.init = pick(['a', '', null, 5, 'x y']);
		for (let k = 0; k < n; k++) steps.push(r() < 0.5 ? { assign: pick(['b', '', null, 7, 'a', 0]) } : { user: pick(['c', 'hello', '', '12']) });
	} else if (kind === 'number') {
		p.init = pick([5, null, 0, 12]);
		for (let k = 0; k < n; k++) steps.push(r() < 0.5 ? { assign: pick([3, null, 0, 42]) } : { user: pick(['7', '007', '', '10', '0']) });
	} else if (kind === 'checkbox' || kind === 'open') {
		p.init = pick([true, false, 1, 0, 'x']);
		for (let k = 0; k < n; k++) steps.push(r() < 0.5 ? { assign: pick([true, false, 1, 0, '', 'y', null]) } : { user: r() < 0.5 });
	} else if (kind === 'content') {
		p.init = pick(['abc', 'x', 3]);
		p.children = 'child';
		for (let k = 0; k < n; k++) steps.push(r() < 0.5 ? { assign: pick(['b', 'zz', 4, '']) } : { user: pick(['typed', 'q', '']) });
	} else if (kind === 'radio' || kind === 'checkboxes' || kind === 'select') {
		const pool = ['a', 'b', 'c', 1, 2];
		const values = [];
		const nv = 2 + int(3);
		while (values.length < nv) {
			const v = pick(pool);
			if (!values.includes(v)) values.push(v);
		}
		p.values = values;
		if (kind === 'radio') {
			p.init = pick([...values, null, 'zz']);
			for (let k = 0; k < n; k++) steps.push(r() < 0.5 ? { assign: pick([...values, null, 'zz']) } : { user: { check: int(values.length), checked: [] } });
		} else if (kind === 'checkboxes') {
			const arr = () => values.filter(() => r() < 0.5);
			// not a nullish initial value: the server throws on it (sec-annex-f-group-nullish)
			p.init = arr();
			// a String bound value is searched with String.prototype.includes (BindGroup step 5.b.ii)
			const assigned = () => {
				const x = r();
				return x < 0.15 ? null : x < 0.45 ? pick(['ab1', 'c2', 'x']) : arr();
			};
			for (let k = 0; k < n; k++) steps.push(r() < 0.5 ? { assign: assigned() } : { user: values.map(() => r() < 0.5) });
		} else {
			p.init = pick([...values, 'zz']);
			for (let k = 0; k < n; k++) steps.push(r() < 0.5 ? { assign: pick([...values, 'zz']) } : { user: int(values.length) });
		}
	}
	return p;
}

const lit = (v) => JSON.stringify(v);

function bindSource(p) {
	const lines = ['<script>'];
	lines.push(`\tlet value = $state(${p.init === undefined ? 'undefined' : lit(p.init)});`);
	if (p.values) lines.push(`\tconst values = ${lit(p.values)};`);
	const assigns = p.steps.filter((s) => 'assign' in s).map((s) => `\t\t() => { value = ${lit(s.assign)}; },`);
	lines.push('\tconst steps = [');
	lines.push(...assigns);
	lines.push('\t];');
	lines.push('\tlet step = 0;');
	lines.push('</script>');
	lines.push('');
	switch (p.kind) {
		case 'text':
			lines.push('<input bind:value />');
			break;
		case 'number':
			lines.push('<input type="number" bind:value />');
			break;
		case 'checkbox':
			lines.push('<input type="checkbox" bind:checked={value} />');
			break;
		case 'open':
			lines.push('<details bind:open={value}><summary>s</summary>d</details>');
			break;
		case 'content':
			lines.push(`<div contenteditable="true" bind:textContent={value}>${p.children}</div>`);
			break;
		case 'radio':
			lines.push('{#each values as v}<input type="radio" bind:group={value} value={v} />{/each}');
			break;
		case 'checkboxes':
			lines.push('{#each values as v}<input type="checkbox" bind:group={value} value={v} />{/each}');
			break;
		case 'select':
			lines.push('<select bind:value>{#each values as v}<option value={v}>{v}</option>{/each}</select>');
			break;
	}
	lines.push('<button onclick={() => steps[step++]()}>next</button>');
	lines.push('<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>');
	return lines.join('\n') + '\n';
}

const BIND_REQS = {
	text: ['bind.value.initial', 'bind.value.input-event', 'bind.runtime.update', 'bind.value.property', 'bind.hydrate.remove-defaults'],
	number: ['bind.value.number', 'bind.value.number-same', 'bind.value.initial'],
	checkbox: ['bind.checked.initial', 'bind.checked.change-event'],
	open: ['bind.open', 'bind.property.bidirectional'],
	content: ['bind.content.set', 'bind.content.input-event'],
	radio: ['bind.group.radio', 'bind.group.value-identity'],
	checkboxes: ['bind.group.checkbox', 'bind.group.order'],
	select: ['bind.select.single', 'bind.select.change-event', 'bind.select.no-match', 'bind.select.value-identity']
};

function bindTest(p, result, id) {
	const read = {
		text: 'el.value',
		number: 'el.value',
		checkbox: 'el.checked',
		open: 'el.open',
		content: 'el.textContent',
		radio: 'els.map((x) => x.checked)',
		checkboxes: 'els.map((x) => x.checked)',
		select: 'el.selectedIndex'
	}[p.kind];
	const user = {
		text: "el.value = s.user; el.dispatchEvent(new window.Event('input', { bubbles: true }));",
		number: "el.value = s.user; el.dispatchEvent(new window.Event('input', { bubbles: true }));",
		checkbox: "el.checked = s.user; el.dispatchEvent(new window.Event('change', { bubbles: true }));",
		open: "el.open = s.user; el.dispatchEvent(new window.Event('toggle'));",
		content: "el.textContent = s.user; el.dispatchEvent(new window.Event('input', { bubbles: true }));",
		radio: "els[s.user.check].checked = true; els[s.user.check].dispatchEvent(new window.Event('change', { bubbles: true }));",
		checkboxes:
			"const changed = Math.max(0, s.user.findIndex((c, i) => c !== els[i].checked)); s.user.forEach((c, i) => (els[i].checked = c)); els[changed].dispatchEvent(new window.Event('change', { bubbles: true }));",
		select: "el.selectedIndex = s.user; el.dispatchEvent(new window.Event('change', { bubbles: true }));"
	}[p.kind];
	const query = { text: 'input', number: 'input', checkbox: 'input', open: 'details', content: 'div', radio: 'input', checkboxes: 'input', select: 'select' }[p.kind];
	const show = (v) => JSON.stringify(v);
	const expected = result.map((x) => ({ value: show(x.value), elem: x.elem }));
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The steps: an assignment of the bound value by the program (the button), or a change of the
 *  element followed by the binding's event. */
const steps = ${JSON.stringify(p.steps)};

/** The bound value (as \`JSON.stringify\` shows it) and the element after the setup and after each
 *  step, as the model computes them (SvelteRender/BindEventsBindings.lean, \`setup\`, \`step\`). */
const expected = ${JSON.stringify(expected)};

export default defineTest({
	spec: ${JSON.stringify(BIND_REQS[p.kind])},
	description: ${JSON.stringify(`A ${p.kind} binding keeps the element and the bound value synchronized in both directions, as the model computes it (generated from the Lean model, seed ${id}; the server output is not modelled, so only the client and hydrate modes run, which also checks that hydration sets up the binding as a client mount does)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick, window }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		const els = [...target.querySelectorAll(${JSON.stringify(query)})];
		const el = els[0];
		const check = (i) => {
			assert.equal(output.textContent, expected[i].value, 'bound value at step ' + i);
			assert.deepEqual(${read}, expected[i].elem, 'element at step ' + i);${
				p.kind === 'text'
					? `
			// bind.value.property: the value property is written, never the \`value\` attribute (in
			// hydrate mode the server's attribute is removed, bind.hydrate.remove-defaults)
			assert.equal(el.hasAttribute('value'), false, 'no value attribute at step ' + i);`
					: ''
			}
		};
		flushSync();
		await tick();
		check(0);
		for (let i = 0; i < steps.length; i++) {
			const s = steps[i];
			if ('assign' in s) button.click();
			else {
				${user}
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

/* ------------------------------------------------------------------------------ order */

function genOrder(r) {
	const int = (n) => Math.floor(r() * n);
	let next = 0;
	let comps = [];
	const label = () => String.fromCharCode(97 + (next++ % 26)) + (next > 26 ? Math.floor(next / 26) : '');
	const mkDirs = () => {
		const ds = [];
		const n = int(3);
		for (let k = 0; k < n; k++) ds.push({ label: label(), kind: r() < 0.5 ? 'use' : 'attach' });
		return ds;
	};
	const mk = (depth) => {
		const x = r();
		const children = [];
		if (depth < 3) {
			const nc = int(3);
			for (let k = 0; k < nc; k++) children.push(mk(depth + 1));
		}
		if (x < 0.15 && depth > 0) {
			const c = { comp: true, name: `C${comps.length}`, children, effects: [label()] };
			comps.push(c);
			return c;
		}
		return { comp: false, dynamic: x > 0.85, dirs: mkDirs(), children };
	};
	const tops = [];
	const nt = 1 + int(2);
	for (let k = 0; k < nt; k++) tops.push(mk(0));
	return { tops, comps };
}

function orderMarkup(nodes, ind) {
	return nodes
		.map((n) => {
			if (n.comp) return `${ind}<${n.name} />\n`;
			const dirs = n.dirs.map((d) => (d.kind === 'use' ? `use:act={'${d.label}'}` : `{@attach att('${d.label}')}`)).join(' ');
			const inner = orderMarkup(n.children, ind + '\t');
			const open = n.dynamic ? `<svelte:element this={'div'}${dirs ? ' ' + dirs : ''}>` : `<div${dirs ? ' ' + dirs : ''}>`;
			const close = n.dynamic ? '</svelte:element>' : '</div>';
			return `${ind}${open}${inner ? '\n' + inner + ind : ''}${close}\n`;
		})
		.join('');
}

const ORDER_SCRIPT = `\timport { act, att } from './directives.js';`;

function orderFiles(p) {
	const files = {};
	const imports = (nodes) => {
		const names = new Set();
		const walk = (ns) => ns.forEach((n) => (n.comp ? names.add(n.name) : walk(n.children)));
		walk(nodes);
		return [...names].sort().map((n) => `\timport ${n} from './${n}.svelte';`);
	};
	files['directives.js'] = `// an action and an attachment that log their application and their teardown, with whether the
// element is still in the document at the teardown
export const act = (node, label) => {
	console.log(label);
	return { destroy: () => console.log('~' + label + (node.isConnected ? ' connected' : '')) };
};
export const att = (label) => (node) => {
	console.log(label);
	return () => console.log('~' + label + (node.isConnected ? ' connected' : ''));
};
`;
	for (const c of p.comps) {
		files[`${c.name}.svelte`] = [
			'<script>',
			ORDER_SCRIPT,
			...imports(c.children),
			'\t$effect(() => {',
			`\t\tconsole.log('${c.effects[0]}');`,
			`\t\treturn () => console.log('~${c.effects[0]}');`,
			'\t});',
			'</script>',
			'',
			orderMarkup(c.children, '').trimEnd(),
			''
		].join('\n');
	}
	files['main.svelte'] = [
		'<script>',
		ORDER_SCRIPT,
		...imports(p.tops),
		'\tlet show = $state(true);',
		'</script>',
		'',
		'{#if show}',
		orderMarkup(p.tops, '\t').trimEnd(),
		'{/if}',
		'<button onclick={() => (show = false)}>hide</button>',
		''
	].join('\n');
	return files;
}

function orderTree(p) {
	const conv = (n) => (n.comp ? { children: n.children.map(conv), effects: n.effects } : { dirs: n.dirs.map((d) => d.label), dynamic: n.dynamic, children: n.children.map(conv) });
	return { children: p.tops.map(conv), effects: [] };
}

function orderReqs(p) {
	const reqs = new Set(['use.order.element', 'use.order.tree', 'use.order.destroy']);
	let dyn = false;
	let comp = p.comps.length > 0;
	const walk = (n) => {
		if (!n.comp && n.dynamic) dyn = true;
		n.children.forEach(walk);
	};
	p.tops.forEach(walk);
	if (dyn) reqs.add('use.order.svelte-element');
	if (comp) reqs.add('use.order.effects');
	return [...reqs];
}

function orderTest(p, res, id) {
	const destroy = res.destroy.map((x) => '~' + x);
	return (
		HEADER +
		`import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(orderReqs(p))},
	description: ${JSON.stringify(`Actions, attachments and the $effects of child components run in the order of the effect tree, and their teardowns run in the same order once the elements have been removed from the document, as the model computes it (generated from the Lean model, seed ${id}; the server output is not modelled, so only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, logs }) {
		flushSync();
		// applyOrder (SvelteRender/BindEventsDirectives.lean)
		assert.deepEqual(logs, ${JSON.stringify(res.apply)});
		const before = logs.length;
		target.querySelector('button').click();
		flushSync();
		// destroyOrder: every teardown sees its element removed (use.order.destroy)
		assert.deepEqual(logs.slice(before), ${JSON.stringify(destroy)});
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ attach */

function genAttach(r) {
	const int = (n) => Math.floor(r() * n);
	const table = [];
	const nt = 3 + int(3);
	for (let k = 0; k < nt; k++) table.push(['f', 'g', 'h', ''][int(4)]);
	let k0 = int(nt);
	const steps = [];
	const n = 3 + int(5);
	let cur = k0;
	for (let i = 0; i < n; i++) {
		if (r() < 0.3) steps.push('rerun');
		else {
			let k = int(nt);
			if (k === cur) k = (k + 1) % nt;
			cur = k;
			steps.push(k);
		}
	}
	return { table, k0, steps };
}

function attachSource(p) {
	return `<script>
	let t = $state(0);
	// the attachments read \`t\`, so they run again when it changes (attach.tracking)
	const make = (name) => (node) => {
		t;
		console.log(name);
		return () => console.log('~' + name);
	};
	const fns = { f: make('f'), g: make('g'), h: make('h') };
	const table = ${JSON.stringify(p.table)};
	let k = $state(${p.k0});
	let show = $state(true);
	const steps = ${JSON.stringify(p.steps)};
	let step = 0;
	const next = () => {
		const s = steps[step++];
		if (s === 'rerun') t++;
		else k = s;
	};
</script>

{#if show}<div {@attach table[k] ? fns[table[k]] : null}></div>{/if}
<button onclick={next}>next</button>
<button onclick={() => (show = false)}>hide</button>
`;
}

function attachInput(p) {
	const events = [{ value: p.table[p.k0] }];
	for (const s of p.steps) events.push(s === 'rerun' ? 'rerun' : { value: p.table[s] });
	events.push('destroy');
	return { family: 'attach', events };
}

function attachTest(p, res, id) {
	// the log after the mount, after each step and after the destruction
	const reqs = new Set(['attach.call', 'attach.cleanup', 'attach.change']);
	let prev = p.table[p.k0];
	for (const s of p.steps) {
		if (s === 'rerun') {
			if (prev) reqs.add('attach.tracking');
			continue;
		}
		const v = p.table[s];
		if (v === prev) reqs.add('attach.same');
		if (!v && prev) reqs.add('attach.to-falsy');
		prev = v;
	}
	return (
		HEADER +
		`import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify([...reqs])},
	description: ${JSON.stringify(`An attachment is cleaned up before it is replaced, re-run or removed with its element, and is not applied again when its expression gives the same function, as the model computes it (generated from the Lean model, seed ${id}; the server output is not modelled, so only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, logs }) {
		const [next, hide] = target.querySelectorAll('button');
		flushSync();
		for (let i = 0; i < ${p.steps.length}; i++) {
			next.click();
			flushSync();
		}
		hide.click();
		flushSync();
		// attachRun (SvelteRender/BindEventsDirectives.lean)
		assert.deepEqual(logs, ${JSON.stringify(res.log)});
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ action */

function genAction(r) {
	const int = (n) => Math.floor(r() * n);
	let obj = 0;
	const val = () => {
		const x = r();
		if (x < 0.4) return int(3);
		if (x < 0.7) return ['a', 'b'][int(2)];
		return { object: ++obj };
	};
	const values = [val()];
	const n = 2 + int(5);
	for (let k = 0; k < n; k++) values.push(val());
	return { values, update: r() < 0.8 };
}

const jsLit = (v) => (v && typeof v === 'object' ? `{ id: ${v.object} }` : JSON.stringify(v));

function actionSource(p) {
	return `<script>
	let p = $state.raw(${jsLit(p.values[0])});
	const act = (node, param) => {
		console.log('call');
		return {
			${p.update ? "update: (v) => console.log('update ' + JSON.stringify(v))," : ''}
			destroy: () => console.log('destroy')
		};
	};
	const steps = [${p.values
		.slice(1)
		.map((v) => `() => (p = ${jsLit(v)})`)
		.join(', ')}];
	let step = 0;
	let show = $state(true);
</script>

{#if show}<div use:act={p}></div>{/if}
<button onclick={() => steps[step++]()}>next</button>
<button onclick={() => (show = false)}>hide</button>
`;
}

function actionTest(p, res, id) {
	const log = res.log.map((x) => x.replace(/\{"object":(\d+)\}/g, '{"id":$1}'));
	const reqs = new Set(['use.call', 'use.destroy', 'use.untracked']);
	reqs.add(p.update ? 'use.update' : 'use.update.absent');
	if (p.update) reqs.add('use.update.comparison');
	return (
		HEADER +
		`import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify([...reqs])},
	description: ${JSON.stringify(`An action is called once, its update is called when its parameter changes under SafeEquals, and destroy is called once at the end, as the model computes it (generated from the Lean model, seed ${id}; the server output is not modelled, so only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, logs }) {
		const [next, hide] = target.querySelectorAll('button');
		flushSync();
		for (let i = 0; i < ${p.values.length - 1}; i++) {
			next.click();
			flushSync();
		}
		hide.click();
		flushSync();
		// actionRun (SvelteRender/BindEventsDirectives.lean)
		assert.deepEqual(logs, ${JSON.stringify(log)});
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ bind:this */

function genThis(r) {
	const int = (n) => Math.floor(r() * n);
	const n = 2 + int(2);
	const init = [];
	for (let k = 0; k < n; k++) init.push(r() < 0.5);
	const shown = [...init];
	const steps = [];
	const ns = 3 + int(5);
	for (let i = 0; i < ns; i++) {
		const k = int(n);
		shown[k] = !shown[k];
		steps.push([k, shown[k]]);
	}
	return { init, steps };
}

function thisSource(p) {
	const blocks = p.init.map((_, k) => `{#if shown[${k}]}<div id="e${k}" bind:this={el}></div>{/if}`);
	return `<script>
	let el = $state(null);
	let shown = $state(${JSON.stringify(p.init)});
	const steps = ${JSON.stringify(p.steps)};
	let step = 0;
	const next = () => {
		const [k, v] = steps[step++];
		shown[k] = v;
	};
</script>

${blocks.join('\n')}
<button onclick={next}>next</button>
<output>{el ? el.id : 'null'}</output>
`;
}

function thisTest(p, res, id) {
	const expected = res.values.map((v) => (v === null ? 'null' : `e${v}`));
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The element that \`el\` refers to after the mount and after each step, as the model computes it
 *  (SvelteRender/BindEventsBindings.lean, \`thisRun\` when an element is created, \`thisDestroy\` when
 *  it is destroyed). */
const expected = ${JSON.stringify(expected)};

export default defineTest({
	spec: ['bind.this.element', 'bind.this.destroy'],
	description: ${JSON.stringify(`Elements that bind bind:this to the same variable assign it when they are created, and their destruction assigns null only if the variable still refers to them, as the model computes it (generated from the Lean model, seed ${id}; the server output is not modelled, so only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		const settle = async () => {
			flushSync();
			await tick();
			await tick();
			flushSync();
		};
		await settle();
		assert.equal(output.textContent, expected[0], 'after the mount');
		for (let i = 1; i < expected.length; i++) {
			button.click();
			await settle();
			assert.equal(output.textContent, expected[i], 'after step ' + i);
		}
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ component prop bindings */

function genProps(r) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	const depth = 1 + int(3);
	const spread = pick(['before', 'after', 'none']);
	const pool = ['a', 'b', 1, 2, 'c'];
	const init = pick(pool);
	const steps = [];
	const ns = 3 + int(4);
	for (let i = 0; i < ns; i++) steps.push([int(depth + 1), pick(pool)]);
	return { depth, spread, init, steps };
}

function propsFiles(p) {
	const files = {};
	const child = (k) => {
		if (k > p.depth) return '';
		if (k > 1) return `<C${k} bind:value {reg} />`;
		const s = `{...{ value: 'spread' }}`;
		return p.spread === 'before' ? `<C1 ${s} bind:value {reg} />` : p.spread === 'after' ? `<C1 bind:value ${s} {reg} />` : `<C1 bind:value {reg} />`;
	};
	files['main.svelte'] = `<script>
	import C1 from './C1.svelte';
	let value = $state(${JSON.stringify(p.init)});
	// the assignments of the steps: level 0 is this component, level k the component Ck
	const setters = [];
	const reg = (k, f) => (setters[k] = f);
	reg(0, (v) => (value = v));
	const steps = ${JSON.stringify(p.steps)};
	let step = 0;
	const next = () => {
		const [k, v] = steps[step++];
		setters[k](v);
	};
</script>

<output>{JSON.stringify(value)}</output>
${child(1)}
<button onclick={next}>next</button>
`;
	for (let k = 1; k <= p.depth; k++) {
		files[`C${k}.svelte`] = `<script>
	${k < p.depth ? `import C${k + 1} from './C${k + 1}.svelte';\n\t` : ''}let { value = $bindable(), reg } = $props();
	reg(${k}, (v) => (value = v));
</script>

<output>{JSON.stringify(value)}</output>
${child(k + 1)}
`;
	}
	return files;
}

function propsTest(p, res, id) {
	const expected = res.values.map((vs) => vs.map((v) => JSON.stringify(v)));
	const reqs = ['bind.component.get', 'bind.component.set', 'bindable.bound.write'];
	if (p.spread !== 'none') reqs.push('bind.component.precedence');
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The value of the prop that each level reads (the parent first) after the mount and after each
 *  step, as the model computes it (SvelteRender/BindEventsBindings.lean, \`propChain\`,
 *  \`propValue\`). */
const expected = ${JSON.stringify(expected)};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`A chain of component prop bindings reads and assigns the parent's state at every level, and a bound prop wins over a spread property of the same name, as the model computes it (generated from the Lean model, seed ${id}; the server output is not modelled, so only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const outputs = [...target.querySelectorAll('output')];
		const [button] = target.querySelectorAll('button');
		flushSync();
		assert.deepEqual(outputs.map((o) => o.textContent), expected[0], 'after the mount');
		for (let i = 1; i < expected.length; i++) {
			button.click();
			flushSync();
			assert.deepEqual(outputs.map((o) => o.textContent), expected[i], 'after step ' + i);
		}
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ hydration of bind:value and bind:checked */

function genHydrate(r) {
	const int = (n) => Math.floor(r() * n);
	const pick = (xs) => xs[int(xs.length)];
	if (r() < 0.5) return { kind: 'text', init: pick(['a', '', null, 5, 'x y']), user: pick(['typed', '', 'a', null]) };
	return { kind: 'checkbox', init: pick([true, false, 1, 0, 'x', null]), toggle: r() < 0.6 };
}

function hydrateFiles(p) {
	const change = p.kind === 'text' ? (p.user === null ? '' : `if (input) input.value = ${JSON.stringify(p.user)};`) : p.toggle ? 'if (input) input.checked = !input.checked;' : '';
	return {
		'Typist.svelte': `<script>
	// a user who changes the server-rendered input before hydration reaches it; on the client the
	// input does not exist yet
	const input = typeof document === 'undefined' ? null : document.querySelector('main input');
	${change}
</script>
`,
		'main.svelte': `<script>
	import Typist from './Typist.svelte';
	let value = $state(${JSON.stringify(p.init)});
</script>

<Typist />
${p.kind === 'text' ? '<input bind:value />' : '<input type="checkbox" bind:checked={value} />'}
<output>{JSON.stringify(value)}</output>
`
	};
}

function hydrateTest(p, res, id) {
	const show = (x) => ({ value: JSON.stringify(x.value), elem: x.elem });
	const reqs = ['bind.hydrate.user-input'];
	if (p.kind === 'text') reqs.push('bind.value.initial', 'bind.server.value');
	else {
		reqs.push('bind.checked.initial', 'bind.server.checked');
		if (p.init === null) reqs.push('bind.checked.nullish');
	}
	return (
		HEADER +
		`import { defineTest } from '#harness';

/** The bound value (as \`JSON.stringify\` shows it) and the ${p.kind === 'text' ? 'value' : 'checked'} property after a client mount and
 *  after hydration, as the model computes them (SvelteRender/BindEventsBindings.lean,
 *  \`${p.kind === 'text' ? 'mountValue' : 'mountChecked'}\`, \`${p.kind === 'text' ? 'hydrateValue' : 'hydrateChecked'}\`). */
const expected = ${JSON.stringify({ client: show(res.mount), hydrate: show(res.hydrate) })};

export default defineTest({
	spec: ${JSON.stringify(reqs)},
	description: ${JSON.stringify(`Hydrating ${p.kind === 'text' ? 'bind:value' : 'bind:checked'} gives what a client mount gives, unless the user changed the server-rendered input before hydration, in which case the input keeps it and the binding assigns it, as the model computes it (generated from the Lean model, seed ${id}; the server output is not modelled, so only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick, mode }) {
		await Promise.resolve();
		flushSync();
		await tick();
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		const x = expected[mode];
		assert.equal(output.textContent, x.value, 'bound value');
		assert.equal(input.${p.kind === 'text' ? 'value' : 'checked'}, x.elem, '${p.kind === 'text' ? 'value' : 'checked'} property');
	}
});
`
	);
}

/* ------------------------------------------------------------------------------ main */

const programs = [];
for (let i = 0; i < count; i++) {
	const id = `${seed}/dispatch/${i}`;
	const p = genDispatch(rng(hash(id)));
	const { inputs, elements } = dispatchInputs(p);
	programs.push({ name: `dispatch-${String(i).padStart(3, '0')}`, id, inputs, files: () => ({ 'main.svelte': dispatchSource(p) }), test: (res) => dispatchTest(p, res, elements, id) });
}
for (let i = 0; i < count; i++) {
	const id = `${seed}/bind/${i}`;
	const p = genBind(rng(hash(id)), i);
	const input = { family: 'bind', kind: p.kind, init: p.init, steps: p.steps.map((s) => ('assign' in s ? { assign: s.assign === undefined ? { undefined: true } : s.assign } : s)) };
	if (p.values) input.values = p.values;
	if (p.children !== undefined) input.children = p.children;
	programs.push({ name: `bind-${String(i).padStart(3, '0')}`, id, inputs: [input], files: () => ({ 'main.svelte': bindSource(p) }), test: (res) => bindTest(p, res[0], id) });
}
for (let i = 0; i < count; i++) {
	const id = `${seed}/order/${i}`;
	const p = genOrder(rng(hash(id)));
	programs.push({ name: `order-${String(i).padStart(3, '0')}`, id, inputs: [{ family: 'order', tree: orderTree(p) }], files: () => orderFiles(p), test: (res) => orderTest(p, res[0], id) });
}
for (let i = 0; i < Math.ceil(count / 2); i++) {
	const id = `${seed}/attach/${i}`;
	const p = genAttach(rng(hash(id)));
	programs.push({ name: `attach-${String(i).padStart(3, '0')}`, id, inputs: [attachInput(p)], files: () => ({ 'main.svelte': attachSource(p) }), test: (res) => attachTest(p, res[0], id) });
}
for (let i = 0; i < Math.ceil(count / 2); i++) {
	const id = `${seed}/action/${i}`;
	const p = genAction(rng(hash(id)));
	programs.push({ name: `action-${String(i).padStart(3, '0')}`, id, inputs: [{ family: 'action', update: p.update, values: p.values }], files: () => ({ 'main.svelte': actionSource(p) }), test: (res) => actionTest(p, res[0], id) });
}

for (let i = 0; i < Math.ceil(count / 2); i++) {
	const id = `${seed}/this/${i}`;
	const p = genThis(rng(hash(id)));
	programs.push({ name: `this-${String(i).padStart(3, '0')}`, id, inputs: [{ family: 'this', init: p.init, steps: p.steps }], files: () => ({ 'main.svelte': thisSource(p) }), test: (res) => thisTest(p, res[0], id) });
}
for (let i = 0; i < Math.ceil(count / 2); i++) {
	const id = `${seed}/props/${i}`;
	const p = genProps(rng(hash(id)));
	programs.push({ name: `props-${String(i).padStart(3, '0')}`, id, inputs: [{ family: 'props', depth: p.depth, spread: p.spread, spreadValue: 'spread', init: p.init, steps: p.steps }], files: () => propsFiles(p), test: (res) => propsTest(p, res[0], id) });
}
for (let i = 0; i < Math.ceil(count / 2); i++) {
	const id = `${seed}/hydrate/${i}`;
	const p = genHydrate(rng(hash(id)));
	const input = { family: 'hydrate', kind: p.kind, init: p.init };
	if (p.kind === 'text' && p.user !== null) input.user = p.user;
	if (p.kind === 'checkbox') input.toggle = p.toggle;
	programs.push({ name: `hydrate-${String(i).padStart(3, '0')}`, id, inputs: [input], files: () => hydrateFiles(p), test: (res) => hydrateTest(p, res[0], id) });
}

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
