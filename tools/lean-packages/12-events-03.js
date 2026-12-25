#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-12-events-03) for the event attributes and the
 * spread event handlers of elements (chapter 12) from the Lean model of a page of elements
 * (formal/lean/SvelteRender/Pkg12Events03*.lean, `svelte-model event-elements`):
 *
 * - types, phases, pointer-capture, empty-type, special: the type and the phase of each name
 *   (event.attr.type, event.attr.capture, event.attr.pointer-capture, event.attr.empty-type,
 *   event.attach.custom-event);
 * - delegated-*, direct-*: which listener runs a handler, for every delegated type and for others
 *   (event.attach.delegated, event.attach.direct, event.spread.delegated, event.spread.handler);
 * - custom-element-*: elements with property setters named like the event attributes
 *   (event.custom-element);
 * - other-case, two-letter-*: keys that start with `On`, `ON` or `oN` (event.spread.other-case);
 * - random-*: random pages.
 *
 * Every dispatch checks the calls in order, each with the phase in which its listener is invoked: a
 * managed listener of the target runs "at target", and a delegated handler "bubbling", in the listener of
 * the mount target. The content attributes of the elements, and the properties assigned to them, are
 * checked too.
 *
 *   node tools/lean-packages/12-events-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-12-events-03';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const TYPE = 'event.attr.type';
const CAPTURE = 'event.attr.capture';
const POINTER = 'event.attr.pointer-capture';
const EMPTY = 'event.attr.empty-type';
const DELEGATED = 'event.attach.delegated';
const DIRECT = 'event.attach.direct';
const CUSTOM = 'event.attach.custom-event';
const ELEMENT = 'event.custom-element';
const SDELEGATED = 'event.spread.delegated';
const SPREAD = 'event.spread.handler';
const OTHER = 'event.spread.other-case';

/**
 * A value: a function that logs the name `fn`, or a String, a Boolean, null or undefined.
 * @typedef {{ fn: string } | string | boolean | null | undefined} Value
 */
/**
 * An element. `items`: its attributes, `[name, value]` with a text value, `[name, { fn }]` with a function
 * expression, `[name, { state }]` with an expression that is not one; `spread`: the object of a spread
 * attribute after them. `dynamic`: a `svelte:element`; `foreign`: an SVG element; `setters`: the property
 * setters of a custom element. `special`: a special element, whose name is the node.
 * @typedef {[string, string | { fn: string } | { state: Value }]} Item
 * @typedef {{ n: string, tag: string, items: Item[], spread?: Record<string, Value>, dynamic?: boolean, foreign?: boolean, setters?: string[], special?: boolean, kids: El[] }} El
 */
/** A function. @param {string} fn */
const f = (fn) => ({ fn });
/** The event attributes `names`, whose functions are called like them. @param {string} n @param {string[]} names @returns {Item[]} */
const on = (n, names) => names.map((name) => [name, f(`${n} ${name}`)]);
/** @param {string} n @param {Item[]} items @param {El[]} [kids] @param {Partial<El>} [more] @returns {El} */
const el = (n, items, kids = [], more = {}) => ({ n, tag: 'div', items, kids, ...more });
/** @param {string} n @param {string[]} keys @returns {Record<string, Value>} */
const handlers = (n, keys) => Object.fromEntries(keys.map((k) => [k, f(`${n} ${k}`)]));
/** @param {'window' | 'document' | 'body'} n @param {string[]} names @returns {El} */
const special = (n, names) => ({ n, tag: `svelte:${n}`, items: on(n, names), special: true, kids: [] });

/**
 * `fire`: an event of a type on a node, that bubbles unless `false` follows; `listen`: user code calls
 * `addEventListener` on a node for a type; `set`: the expression of an attribute, or a key of the object of
 * a spread attribute, gets a new value; `dom`: the attributes and assigned properties of an element.
 * @typedef {['fire', string, string, boolean?] | ['listen', string, string] | ['set', string, string, Value] | ['dom', string]} Step
 * @typedef {{ name: string, spec: string[], what: string, els: El[], steps: Step[] }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} what @param {El[]} els @param {Step[]} steps */
const add = (name, spec, what, els, steps) => cases.push({ name, spec, what, els, steps });
/** @param {string} n @param {string[]} types @returns {Step[]} */
const fire = (n, types) => types.map((t) => ['fire', n, t]);

// ---- directed cases ----------------------------------------------------------------------------
const NAMES = ['onclick', 'onClick', 'onCLICK', 'onmyevent', 'onmyEvent', 'onMyEvent', 'onmy-event', 'onfoo-bar', 'onfoo:bar', 'on-x', 'onon', 'onxCapture'];
const TYPES = ['click', 'Click', 'CLICK', 'myevent', 'myEvent', 'MyEvent', 'my-event', 'foo-bar', 'foo:bar', '-x', 'on', 'xCapture', 'x', 'onclick', 'other'];
add('types', [TYPE, CUSTOM], 'an event attribute listens to exactly the type that is the rest of its name, also for types that the host does not know, and is not set as an attribute', [
	el('a', on('a', NAMES))
], [...fire('a', TYPES), ['dom', 'a']]);
add('types-spread', [TYPE, CUSTOM, SPREAD], 'a key of a spread object that starts with on listens to exactly the type that is the rest of the key, and is not set as an attribute', [
	el('a', [], [], { spread: handlers('a', NAMES) })
], [...fire('a', TYPES), ['dom', 'a']]);

const PHASES = ['onclick', 'onclickcapture', 'onwheel', 'onwheelcapture', 'onmyevent', 'onmyeventcapture', 'oncapturecapture'];
for (const spread of [false, true])
	add(`phases${spread ? '-spread' : ''}`, [CAPTURE, spread ? SDELEGATED : DIRECT], `the handlers of ${spread ? 'keys' : 'attributes'} with the capture suffix run in the capture phase, from the outside inwards, and the others in the target and bubble phases, also for an event that does not bubble`, [
		el('a', spread ? [] : on('a', PHASES), [el('b', [], [el('c', spread ? [] : on('c', PHASES), [], spread ? { spread: handlers('c', PHASES) } : {})])], spread ? { spread: handlers('a', PHASES) } : {})
	], ['click', 'wheel', 'myevent', 'capture'].flatMap((t) => /** @type {Step[]} */ ([['fire', 'c', t], ['fire', 'c', t, false]])));

const POINTERS = ['got', 'lost'].flatMap((p) => [`on${p}pointercapture`, `on${p}pointercapturecapture`]);
add('pointer-capture', [POINTER, SPREAD], 'ongotpointercapture and onlostpointercapture listen in the bubble phase, with a second capture suffix in the capture phase, as attributes and in a spread object', [
	el('a', on('a', POINTERS), [el('b', [], [], { spread: handlers('b', POINTERS) }), el('c', on('c', POINTERS))])
], ['b', 'c'].flatMap((n) => fire(n, ['gotpointercapture', 'lostpointercapture', 'gotpointer', 'lostpointer'])));

add('empty-type', [EMPTY, SPREAD], 'the attribute on listens to the type that is the empty String and oncapture in the capture phase, as attributes and in a spread object; neither is set as an attribute, while on with a text value is an attribute and no handler', [
	el('a', on('a', ['on', 'oncapture']), [el('b', [], [], { spread: handlers('b', ['on', 'oncapture']) }), el('c', [['on', { state: f('c on') }], ...on('c', ['oncapture'])]), el('d', [['on', 'text']])])
], [...fire('b', ['', 'on', 'capture']), ...fire('c', ['']), ['fire', 'c', '', false], ...fire('d', ['']), ['dom', 'a'], ['dom', 'b'], ['dom', 'c'], ['dom', 'd']]);

const LIST = ['beforeinput', 'click', 'change', 'dblclick', 'contextmenu', 'focusin', 'focusout', 'input', 'keydown', 'keyup', 'mousedown', 'mousemove', 'mouseout', 'mouseover', 'mouseup', 'pointerdown', 'pointermove', 'pointerout', 'pointerover', 'pointerup', 'touchend', 'touchmove', 'touchstart'];
const REST = ['auxclick', 'blur', 'focus', 'mouseenter', 'mouseleave', 'pointerenter', 'pointerleave', 'pointercancel', 'touchcancel', 'wheel', 'scroll', 'submit', 'reset', 'invalid', 'select', 'keypress', 'load', 'play', 'transitionend', 'animationend', 'toggle', 'cancel', 'close', 'copy', 'paste', 'drag', 'drop', 'myevent'];
/** @param {string} n @param {string[]} types @param {string} suffix @param {boolean} spread @returns {El} */
const listeners = (n, types, suffix, spread) => {
	const names = types.map((t) => `on${t}${suffix}`);
	return spread ? el(n, [], [], { spread: handlers(n, names) }) : el(n, on(n, names));
};
for (const spread of [false, true]) {
	const s = spread ? '-spread' : '';
	const kind = spread ? 'spread event handlers' : 'event attributes';
	add(`delegated${s}`, [spread ? SDELEGATED : DELEGATED], `the ${kind} for every delegated event type are run by the listener of the mount target, after a native listener of the parent`, [
		el('a', [], [listeners('b', LIST, '', spread)])
	], [...LIST.map((t) => /** @type {Step} */ (['listen', 'a', t])), ...fire('b', LIST), ['fire', 'b', 'click', false], ['dom', 'b']]);
	add(`direct${s}`, [spread ? SDELEGATED : DIRECT, ...(spread ? [SPREAD] : [])], `the ${kind} for other types are run by a listener on the element, before a native listener of the parent`, [
		el('a', [], [listeners('b', REST, '', spread)])
	], [...REST.map((t) => /** @type {Step} */ (['listen', 'a', t])), ...fire('b', REST), ['fire', 'b', 'focus', false], ['dom', 'b']]);
	add(`direct-capture${s}`, [CAPTURE, spread ? SDELEGATED : DIRECT], `the ${kind} for delegated event types with the capture suffix are run by a listener on the element in the capture phase`, [
		el('a', [], [listeners('b', LIST, 'capture', spread)], { items: on('a', ['onclickcapture', 'oninputcapture']) })
	], [...LIST.map((t) => /** @type {Step} */ (['listen', 'a', t])), ...fire('b', LIST), ['dom', 'b']]);
}
add('expressions', [TYPE, DELEGATED, DIRECT], 'event attributes whose values are expressions: undefined, null and functions that change', [
	el('a', [['onclick', { state: null }], ['onwheel', { state: undefined }], ['onmyeventcapture', { state: f('a 1') }]], [el('b', [['onclick', { state: f('b 1') }], ['onwheel', { state: f('b 1') }]])])
], [
	...fire('b', ['click', 'wheel', 'myevent']), ['set', 'a', 'onclick', f('a 2')], ['set', 'a', 'onwheel', f('a 2')], ['set', 'a', 'onmyeventcapture', undefined], ['set', 'b', 'onclick', null], ['set', 'b', 'onwheel', f('b 2')],
	...fire('b', ['click', 'wheel', 'myevent']), ['dom', 'a'], ['dom', 'b']
]);
add('spread-values', [SPREAD, SDELEGATED], 'keys of a spread object whose values are undefined, null and functions that change', [
	el('a', [], [el('b', [['title', 't']], [], { spread: { onclick: f('b 1'), onwheel: f('b 1'), onmyeventcapture: undefined, onclickcapture: null } })], { spread: { onclick: null, onwheel: undefined, onmyevent: f('a 1'), lang: 'en' } })
], [
	...fire('b', ['click', 'wheel', 'myevent']), ['set', 'a', 'onclick', f('a 2')], ['set', 'a', 'onwheel', f('a 2')], ['set', 'a', 'onmyevent', undefined], ['set', 'b', 'onclick', null], ['set', 'b', 'onwheel', f('b 2')], ['set', 'b', 'onclickcapture', f('b 2')],
	...fire('b', ['click', 'wheel', 'myevent']), ['set', 'b', 'onclick', f('b 3')], ['set', 'b', 'onwheel', null], ['set', 'b', 'onclickcapture', undefined], ...fire('b', ['click', 'wheel']), ['dom', 'a'], ['dom', 'b']
]);
add('spread-precedence', [SPREAD, TYPE], 'an event attribute and a spread object with the same key, of an element and of a svelte:element: one handler for each key', [
	el('a', on('a', ['onclick', 'onwheel', 'onmy-event']), [], { spread: { onclick: f('a spread'), onwheel: null } }),
	el('b', on('b', ['onclick', 'onwheelcapture', 'onMyEvent', 'onmyevent']), [], { dynamic: true }),
	el('c', on('c', ['onclick', 'on']), [], { dynamic: true, spread: { onclick: undefined, onmyevent: f('c spread') } })
], [...fire('a', ['click', 'wheel', 'my-event']), ...fire('b', ['click', 'wheel', 'MyEvent', 'myevent']), ...fire('c', ['click', '', 'myevent']), ['dom', 'a'], ['dom', 'b'], ['dom', 'c']]);

add('special', [TYPE, CAPTURE, POINTER, EMPTY], 'the types and phases of event attributes of svelte:window, svelte:document and svelte:body', [
	special('window', ['onclick', 'onclickcapture', 'onClick', 'onmy-event', 'on', 'oncapture', 'ongotpointercapture', 'ongotpointercapturecapture']),
	special('document', ['onclick', 'onclickcapture', 'onmyevent', 'on', 'onlostpointercapture', 'onlostpointercapturecapture']),
	special('body', ['onclick', 'onclickcapture', 'onMyEvent', 'oncapture', 'ongotpointercapture', 'ongotpointercapturecapture']),
	el('a', on('a', ['onclick', 'onclickcapture', 'on']))
], [...fire('a', ['click', 'Click', 'my-event', 'myevent', 'MyEvent', '', 'gotpointercapture', 'lostpointercapture', 'gotpointer']), ...fire('body', ['click', '']), ['fire', 'a', 'click', false]]);

const SETTERS = ['onclick', 'onmyevent', 'onclickcapture', 'onfoo', 'onfoocapture', 'label'];
const CE = ['onclick', 'onclickcapture', 'onmyevent', 'onfoo', 'onmy-event', 'onMyEvent'];
add('custom-element', [ELEMENT, DELEGATED, DIRECT, CUSTOM], 'the event attributes of a custom element add listeners or delegated handlers, and call no property setter of the same name, also when their values change, while the setter of another attribute is called', [
	el('a', [...on('a', CE), ['onfoocapture', { state: f('a state') }], ['label', { state: 'l' }], ['data-x', { state: 'x' }]], [], { tag: 'defined', setters: SETTERS }),
	el('b', [...on('b', CE), ['onfoocapture', { state: null }], ['label', { state: 'l' }]], [], { tag: 'undefined' }),
	el('c', on('c', CE), [], { tag: 'defined', setters: SETTERS })
], [['listen', 'target', 'click'], ...['a', 'b', 'c'].flatMap((n) => fire(n, ['click', 'myevent', 'foo', 'my-event', 'MyEvent'])), ['dom', 'a'], ['dom', 'b'], ['dom', 'c'],
	['set', 'a', 'onfoocapture', f('a new')], ['set', 'a', 'label', 'm'], ['set', 'a', 'data-x', 'y'], ['set', 'b', 'onfoocapture', f('b new')], ['set', 'b', 'label', null], ...fire('a', ['foo']), ...fire('b', ['foo']), ['dom', 'a'], ['dom', 'b']]);
add('custom-element-spread', [ELEMENT, SPREAD, SDELEGATED], 'the event handlers in a spread object on a custom element call no property setter of the same name', [
	el('a', on('a', ['onfoo']), [], { tag: 'defined', setters: SETTERS, spread: { ...handlers('a', ['onclick', 'onclickcapture', 'onmyevent', 'onmy-event']), label: 'l' } })
], [...fire('a', ['click', 'myevent', 'foo', 'my-event']), ['set', 'a', 'onclick', f('a 2')], ['set', 'a', 'onmyevent', null], ['set', 'a', 'label', 'm'], ...fire('a', ['click', 'myevent']), ['dom', 'a']]);

add('other-case', [OTHER], 'keys of more than two code points that start with On, ON or oN are neither event handlers nor attributes', [
	el('a', [], [], { spread: { ...handlers('a', ['OnClick', 'ONCLICK', 'oNclick', 'Onclick', 'OnclickCapture', 'ONmyevent']), 'On-x': 'text', ONE: 'text', oNx: true, once: f('a once'), o: 'o', no: 'no' } }),
	el('b', [], [], { dynamic: true, spread: { OnClick: f('b OnClick'), oNx: 'text', onclick: f('b onclick') } }),
	el('c', [['Onfoo', 'text'], ['OnClick', { state: f('c OnClick') }], ['onclick', f('c onclick')]], [], { dynamic: true })
], [...['a', 'b', 'c'].flatMap((n) => fire(n, ['click', 'Click', 'CLICK', 'myevent', 'e', 'x', '-x', 'foo', 'ce'])), ['dom', 'a'], ['dom', 'b'], ['dom', 'c'], ['set', 'a', 'oNx', 'other'], ['set', 'a', 'OnClick', 'text'], ...fire('a', ['Click']), ['dom', 'a']]);
for (const [k, name] of [['On', 'capitalized'], ['ON', 'upper'], ['oN', 'inverted']])
	add(`two-letter-${name}`, [OTHER, EMPTY], `the key ${k} is an attribute and not an event handler, on an HTML element, an SVG element and a svelte:element; its value changes and is removed`, [
		el('a', [], [], { spread: { [k]: 'one', title: 't' } }),
		el('b', [], [], { tag: 'g', foreign: true, spread: { [k]: 'one' } }),
		el('c', [[k, 'one'], ['on', f('c on')]], [], { dynamic: true }),
		el('d', [], [], { spread: { [k]: f(`d ${k}`), on: f('d on') } }),
		el('e', [], [], { spread: { [k]: true } })
	], [
		...['a', 'b', 'c', 'd'].flatMap((n) => /** @type {Step[]} */ ([['dom', n], ['fire', n, '']])), ['dom', 'e'],
		['set', 'a', k, 'two'], ['set', 'b', k, 'two'], ['set', 'e', k, false], ['dom', 'a'], ['dom', 'b'], ['dom', 'e'],
		['set', 'a', k, null], ['set', 'b', k, undefined], ['set', 'd', k, 'text'], ['dom', 'a'], ['dom', 'b'], ['dom', 'd'], ...fire('d', [''])
	]);

// ---- random cases ------------------------------------------------------------------------------
/** @param {number} seed */
function rng(seed) {
	let s = seed >>> 0;
	return () => {
		s = (s + 0x6d2b79f5) >>> 0;
		let t = s;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
const POOL = ['click', 'Click', 'input', 'wheel', 'myevent', 'my-event', 'gotpointercapture', ''];
for (let seed = 1; seed <= 6; seed++) {
	const r = rng(seed * 104729);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[Math.floor(r() * xs.length)];
	/** @param {string[]} ns @returns {El[]} */
	const tree = (ns) => {
		if (!ns.length) return [];
		const [n, ...rest] = ns;
		const cut = r() < 0.7 ? rest.length : Math.floor(r() * (rest.length + 1));
		/** @type {Set<string>} */
		const names = new Set();
		for (let i = 0; i < 6; i++) names.add(`${r() < 0.85 ? 'on' : pick(['On', 'ON', 'oN'])}${pick(POOL)}${r() < 0.3 ? 'capture' : ''}`);
		const kids = tree(rest.slice(0, cut));
		const spread = r() < 0.5;
		// at most one key of two letters: they are one attribute; other cases of `on` only in the spread
		const lone = [...names].filter((k) => /^(On|ON|oN)$/.test(k));
		const keys = [...names].filter((k) => (k.startsWith('on') || spread) && !lone.slice(1).includes(k));
		const made = spread ? el(n, [], kids, { spread: Object.fromEntries(keys.map((k) => [k, lone.includes(k) ? 'text' : f(`${n} ${k}`)])) }) : el(n, on(n, keys), kids);
		return [made, ...tree(rest.slice(cut))];
	};
	const names = [...'abcde'];
	const els = tree(names);
	/** @type {Step[]} */
	const steps = [];
	for (const t of POOL.slice(0, 5)) steps.push(['listen', pick(names), t]);
	for (const n of names.slice(2)) for (const t of POOL) steps.push(['fire', n, t, r() < 0.85]);
	for (const n of names) steps.push(['dom', n]);
	add(`random-${seed}`, [TYPE, CAPTURE, DELEGATED, DIRECT, SDELEGATED, OTHER], `random elements with event attributes and spread attributes (seed ${seed})`, els, steps);
}

// ---- the operations of the model ---------------------------------------------------------------
/** The nodes that exist before the component: the document, the window, `html`, `body` and `main`. */
const FIXED = { document: 0, window: 1, html: 2, body: 3, target: 4 };
/** @param {El[]} els @returns {El[]} */
const flat = (els) => els.flatMap((e) => [e, ...flat(e.kids)]);
/** The name of the custom element. @param {Case} c @param {El} e */
const tagOf = (c, e) => (e.tag === 'defined' || e.tag === 'undefined' ? `f12e03-${c.name}-${e.tag}` : e.tag);
/** A function has no name of its own in the model: its name is that of the log. @param {Value} v */
const json = (v) => (v === undefined ? { undefined: true } : v !== null && typeof v === 'object' ? { name: v.fn } : v);

/** @param {Case} c */
function toModel(c) {
	/** @type {Map<string, number>} */
	const id = new Map(Object.entries(FIXED));
	let size = 2;
	/** @type {any[]} */
	const ops = [];
	/** @type {Map<string, number>} */
	const exprs = new Map();
	const of = (/** @type {string} */ n) => {
		const v = id.get(n);
		if (v === undefined) throw new Error(`${c.name}: no node ${n}`);
		return v;
	};
	const expr = (/** @type {string} */ name, /** @type {Value} */ v) => {
		exprs.set(name, exprs.size);
		ops.push(['set', exprs.get(name), json(v)]);
		return exprs.get(name);
	};
	const content = (/** @type {El[]} */ els, /** @type {number} */ parent) => {
		for (const e of els) {
			if (e.special) {
				for (const [name, v] of e.items) ops.push(['special', of(e.n), name, json(/** @type {Value} */ (v))]);
				continue;
			}
			/** @type {any[]} */
			const items = [['text', 'data-n', e.n]];
			for (const [name, v] of e.items) {
				if (typeof v === 'string') items.push(['text', name, v]);
				else if ('fn' in v) items.push(['expr', name, { name: v.fn }]);
				else items.push(['expr', name, expr(`${e.n} ${name}`, v.state)]);
			}
			if (e.spread) items.push(['spread', Object.entries(e.spread).map(([k, v]) => [k, expr(`${e.n} ${k}`, v)])]);
			id.set(e.n, size++);
			ops.push(['element', { name: tagOf(c, e), foreign: !!e.foreign, setters: e.setters ?? [] }, !!e.dynamic, items], ['insert', of(e.n), parent]);
			content(e.kids, of(e.n));
		}
	};
	for (const [n, p] of [['html', 0], ['body', FIXED.html], ['target', FIXED.body]]) {
		ops.push(['create'], ['insert', size++, p]);
		if (of(String(n)) !== size - 1) throw new Error('fixed nodes');
	}
	ops.push(['mount', FIXED.target]);
	content(c.els, FIXED.target);
	const all = flat(c.els);
	for (const s of c.steps) {
		if (s[0] === 'listen') ops.push(['listen', of(s[1]), s[2], false, null, { name: `native ${s[1]}` }]);
		else if (s[0] === 'dom') ops.push(['dom', of(s[1])]);
		else if (s[0] === 'fire') ops.push(['dispatch', of(s[1]), s[2], false, s[3] ?? true, true]);
		else {
			const n = exprs.get(`${s[1]} ${s[2]}`);
			const e = all.find((x) => x.n === s[1]);
			if (n === undefined || !e) throw new Error(`${c.name}: no expression ${s[1]} ${s[2]}`);
			ops.push(['set', n, json(s[3])]);
			ops.push(['update', of(s[1])]);
		}
	}
	return { steps: ops, of };
}

// ---- the Svelte program ------------------------------------------------------------------------
/** @param {any} x */
const q = (x) => JSON.stringify(x);
/** A string literal. @param {string} s */
const str = (s) => (s.includes("'") ? q(s) : `'${s}'`);
/** @param {Value} v */
const made = (v) => (v !== null && typeof v === 'object' ? `fn(${str(v.fn)})` : typeof v === 'string' ? str(v) : String(v));
/** A property key. @param {string} k */
const key = (k) => (/^[a-zA-Z_]\w*$/.test(k) ? k : str(k));

/** @param {Case} c */
function program(c) {
	const all = flat(c.els);
	const states = all.flatMap((e) => e.items.filter(([, v]) => typeof v === 'object' && 'state' in v).map(([name, v]) => `\t\t${str(`${e.n} ${name}`)}: ${made(/** @type {any} */ (v).state)}`));
	const spreads = all.filter((e) => e.spread);
	/** @param {El[]} els @param {string} indent @returns {string} */
	const markup = (els, indent) =>
		els
			.map((e) => {
				const items = e.items.map(([name, v]) =>
					typeof v === 'string' ? ` ${name}="${v}"` : 'fn' in v ? ` ${name}={() => log(${str(v.fn)})}` : ` ${name}={values[${str(`${e.n} ${name}`)}]}`);
				if (e.special) return `${indent}<${e.tag}${items.join('')} />\n`;
				const tag = e.dynamic ? 'svelte:element' : tagOf(c, e);
				const open = `${indent}<${tag}${e.dynamic ? ` this="${e.tag}"` : ''} data-n="${e.n}"${items.join('')}${e.spread ? ` {...objects.${e.n}}` : ''}>`;
				const text = e.kids.length ? `${open}\n${markup(e.kids, indent + '\t')}${indent}</${tag}>\n` : `${open}${e.foreign ? '' : e.n}</${tag}>\n`;
				return e.foreign ? `${indent}<svg>${text.trim()}</svg>\n` : text;
			})
			.join('');
	const inline = all.some((e) => e.items.some(([, v]) => typeof v === 'object' && 'fn' in v));
	const made_ = [...states, ...spreads.flatMap((e) => Object.values(e.spread ?? {}).map(made))].some((x) => x.includes('fn('));
	const defined = all.filter((e) => e.tag === 'defined')[0];
	let out = '';
	if (defined) {
		out += `<script module>\n\timport { element } from './page.js';\n\n\t// the setters record each call\n\telement('${tagOf(c, defined)}', [${(defined.setters ?? []).map(str).join(', ')}]);\n</script>\n\n`;
	}
	const imports = ['events', ...(made_ ? ['fn'] : []), ...(inline ? ['log'] : [])];
	let script = `\timport { ${imports.join(', ')} } from './page.js';\n\n\texport const page = events;\n`;
	if (states.length) script += `\n\tlet values = $state.raw({\n${states.join(',\n')}\n\t});\n`;
	if (spreads.length) script += `\n\tlet objects = $state.raw({\n${spreads.map((e) => `\t\t${e.n}: {\n${Object.entries(e.spread ?? {}).map(([k, v]) => `\t\t\t${key(k)}: ${made(v)}`).join(',\n')}\n\t\t}`).join(',\n')}\n\t});\n`;
	const sets = c.steps.filter((s) => s[0] === 'set').map((s) => all.find((e) => e.n === s[1])?.spread?.hasOwnProperty(/** @type {string} */ (s[2])));
	if (sets.includes(false) || sets.includes(undefined)) script += '\n\texport function set(name, value) {\n\t\tvalues = { ...values, [name]: value };\n\t}\n';
	if (sets.includes(true)) script += '\n\texport function spread(name, key, value) {\n\t\tobjects = { ...objects, [name]: { ...objects[name], [key]: value } };\n\t}\n';
	return `${out}<script>\n${script}</script>\n\n${markup(c.els, '')}`;
}

const PAGE = `// Generated by tools/lean-packages/12-events-03.js. Do not edit: regenerate.
/** The event that is being dispatched, and the calls. */
let event = null;
let calls = [];

/** Records a call, with the phase in which the listener that makes it is invoked. */
export function log(name) {
	calls.push(\`\${name}: \${['none', 'capturing', 'at target', 'bubbling'][event.eventPhase]}\`);
}

/** A function that records its calls. */
export const fn = (name) => () => log(name);

/** Defines a custom element whose property setters \`names\` record each call. */
export function element(tag, names) {
	if (customElements.get(tag)) return;
	class Element extends HTMLElement {}
	for (const name of names) {
		Object.defineProperty(Element.prototype, name, {
			configurable: true,
			enumerable: true,
			get() {
				return undefined;
			},
			set(value) {
				(this.assigned ??= new Map()).set(name, String(value));
			}
		});
	}
	customElements.define(tag, Element);
}

export const events = {
	fn,
	/** Dispatches an event and returns the calls. */
	fire(node, type, bubbles = true) {
		event = new (type.includes('y') ? CustomEvent : Event)(type, { bubbles, cancelable: true });
		calls = [];
		node.dispatchEvent(event);
		event = null;
		return calls;
	},
	/** The attributes of an element except \`data-n\`, and the properties assigned to a custom element. */
	dom(node) {
		const attributes = [...node.attributes].filter((a) => a.name !== 'data-n').map((a) => \`\${a.name}="\${a.value}"\`);
		return [...attributes, ...[...(node.assigned ?? [])].map(([name, value]) => \`.\${name}=\${value}\`)].sort();
	}
};
`;

/** @param {Case} c @param {any[]} results @param {(n: string) => number} of */
function testBody(c, results, of) {
	/** @type {string[]} */
	const lines = [];
	let i = 0;
	const node = (/** @type {string} */ n) => (['document', 'window', 'target'].includes(n) ? n : n === 'body' ? 'document.body' : `node('${n}')`);
	const all = flat(c.els);
	let dirty = true;
	let doms = 0;
	const flush = () => {
		// a managed listener for a touch, pointer or wheel type is added in a microtask
		if (dirty) lines.push('flushSync();', 'await Promise.resolve();');
		dirty = false;
	};
	/** @param {string} head @param {string[]} items @param {string} label */
	const equal = (head, items, label) => {
		const one = `assert.deepEqual(${head}, [${items.map(str).join(', ')}], ${str(label)});`;
		if (one.length < 150) lines.push(one);
		else lines.push(`assert.deepEqual(${head}, [`, ...items.map((x, k) => `\t${str(x)}${k < items.length - 1 ? ',' : ''}`), `], ${str(label)});`);
	};
	for (const s of c.steps) {
		if (s[0] === 'fire') {
			flush();
			const t = of(s[1]);
			const calls = results[i++].map((/** @type {[string, number, boolean]} */ [n, at, capture]) => `${n}: ${at === t ? 'at target' : capture ? 'capturing' : 'bubbling'}`);
			equal(`page.fire(${node(s[1])}, ${str(s[2])}${s[3] === false ? ', false' : ''})`, calls, `${s[2] === '' ? 'the empty type' : s[2]} on ${s[1]}${s[3] === false ? ', not bubbling' : ''}`);
		} else if (s[0] === 'dom') {
			flush();
			const r = results[i++];
			const e = all.find((x) => x.n === s[1]);
			// the model records assignments to properties of the host too; only those of a custom element are seen
			const want = [...r.attributes.filter((/** @type {string[]} */ a) => a[0] !== 'data-n').map((/** @type {string[]} */ a) => `${a[0]}="${a[1]}"`), ...(e?.setters ? r.properties : []).map((/** @type {string[]} */ p) => `.${p[0]}=${p[1]}`)].sort();
			equal(`page.dom(${node(s[1])})`, want, `the attributes of ${s[1]} (${++doms})`);
		} else {
			dirty = true;
			if (s[0] === 'listen') lines.push(`${node(s[1])}.addEventListener('${s[2]}', page.fn('native ${s[1]}'));`);
			else if (all.find((e) => e.n === s[1])?.spread?.hasOwnProperty(s[2])) lines.push(`instance.spread('${s[1]}', '${s[2]}', ${made(s[3]).replace('fn(', 'page.fn(')});`);
			else lines.push(`instance.set('${s[1]} ${s[2]}', ${made(s[3]).replace('fn(', 'page.fn(')});`);
		}
	}
	const has = (/** @type {string} */ t) => lines.some((l) => l.includes(t));
	const body = ['const { page } = instance;', "const node = (/** @type {string} */ n) => target.querySelector(`[data-n=\"${n}\"]`);", ...lines];
	const args = ['target', 'assert', ...(has('document.') ? ['document'] : []), 'flushSync', 'instance'];
	return `\tasync test({ ${args.join(', ')} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}\n`;
}

// ---- output ------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
let dispatches = 0;
let calls = 0;
for (const c of cases) {
	const { steps, of } = toModel(c);
	const out = JSON.parse(execFileSync(BIN, ['event-elements'], { input: q({ top: [FIXED.html, FIXED.body], steps }), encoding: 'utf8' }));
	const fired = out.results.filter((/** @type {any} */ r) => Array.isArray(r));
	dispatches += fired.length;
	calls += fired.flat().length;
	files.set(`${c.name}/main.svelte`, program(c));
	files.set(`${c.name}/page.js`, PAGE);
	files.set(
		`${c.name}/test.js`,
		'// Generated by tools/lean-packages/12-events-03.js from the Lean model of a page of elements\n' +
			'// (formal/lean/SvelteRender/Pkg12Events03*.lean, Annex D). Do not edit: regenerate.\n' +
			"import { defineTest } from '#harness';\n\n" +
			`export default defineTest({\n\tspec: ${q(c.spec)},\n` +
			`\tdescription: ${q(`${c.what} (generated from the Lean model; client only: the events of the test do not depend on how the component was created)`)},\n` +
			`\tkind: 'runtime',\n\tisolate: true, // the form reset listener of another test's binding rejects a "reset" event of other elements (Annex F)\n\tmodes: ['client'],\n\tcompileOptions: { runes: true },\n\n${testBody(c, out.results, of)}});\n`
	);
}
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const file of present) if (!files.has(file)) problems.push(`extra: ${file}`);
	for (const [file, text] of files) {
		const p = path.join(OUT, file);
		if (!fs.existsSync(p)) problems.push(`missing: ${file}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${file}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [file, text] of files) {
		const p = path.join(OUT, file);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(q({ tests: cases.length, dispatches, calls }));
}
