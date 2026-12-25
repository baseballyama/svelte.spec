#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-12-events-02) for what an event handler
 * receives and which listener runs it (chapter 12) from the Lean model of a page whose listeners are
 * added by event attributes, spread attributes, `on` and `addEventListener`
 * (formal/lean/SvelteRender/Pkg12Events02*.lean, `svelte-model event-page`):
 *
 * - boundary-*: the delegated handlers that a managed listener runs first
 *   (event.delegate.managed-boundary);
 * - stop-*: handlers that stop propagation at a node with managed listeners
 *   (event.delegate.stop-managed);
 * - native-*: delegated handlers after native listeners (event.delegate.after-native);
 * - this-*: the this value and the arguments (event.handler.this-and-arguments, event.delegate.this,
 *   event.spread.this-and-arguments);
 * - passive-*: the effect of `preventDefault()`, which is none in a passive listener
 *   (event.attach.passive, event.spread.passive);
 * - random-*: random pages.
 *
 * Every dispatch checks the calls in order, with the this value and the arguments of each, and
 * `event.defaultPrevented`. Every case is a tree of elements and a list of steps. The script translates
 * it to the operations of the model and to a Svelte program with a test.
 *
 *   node tools/lean-packages/12-events-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-12-events-02';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const BOUNDARY = 'event.delegate.managed-boundary';
const STOP = 'event.delegate.stop-managed';
const NATIVE = 'event.delegate.after-native';
const DTHIS = 'event.delegate.this';
const HTHIS = 'event.handler.this-and-arguments';
const STHIS = 'event.spread.this-and-arguments';
const PASSIVE = 'event.attach.passive';
const SPASSIVE = 'event.spread.passive';

/**
 * A function of user code: its name in the log and, after a space, what it does (`stop`, `imm`,
 * `throws`, `prevent`), for example `'button stop'`.
 * @typedef {string} Fn
 */
/**
 * An element. `on`: its event attributes, a function expression each, or with `=` before the function
 * an expression that is evaluated at each call; `spread`: the object of its spread attribute.
 * `special`: a special element, whose name is the node.
 * @typedef {{ n: string, tag: string, on?: Record<string, Fn>, spread?: Record<string, Fn>, special?: boolean, kids: El[] }} El
 */
/** @param {string} n @param {Record<string, Fn>} [on] @param {El[]} [kids] @param {string} [tag] @returns {El} */
const el = (n, on = {}, kids = [], tag = 'div') => ({ n, tag, on, kids });
/** @param {string} n @param {Record<string, Fn>} spread @param {El[]} [kids] @returns {El} */
const spr = (n, spread, kids = []) => ({ n, tag: 'div', spread, kids });
/** @param {'window' | 'document' | 'body'} n @param {Record<string, Fn>} on @returns {El} */
const special = (n, on) => ({ n, tag: `svelte:${n}`, on, special: true, kids: [] });

/**
 * `on`: the `on` function; `listen`: `addEventListener`. `set`: the expression of the attribute `name`
 * of an element gets a new value; `spread`: the object of a spread attribute gets a new value for a key.
 * `fire`: a new event.
 * @typedef {['on' | 'listen', string, string, Fn, { capture?: boolean, passive?: boolean }?]
 *   | ['set' | 'spread', string, string, Fn | null] | ['fire', string, string]} Step
 * @typedef {{ name: string, spec: string[], what: string, els: El[], steps: Step[], throws?: boolean }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} what @param {El[]} els @param {Step[]} steps @param {boolean} [throws] */
const add = (name, spec, what, els, steps, throws) => cases.push({ name, spec, what, els, steps, throws });

// ---- directed cases ----------------------------------------------------------------------------
add('boundary-order', [BOUNDARY, NATIVE], 'managed listeners on two ancestors and on the mount target run the delegated handlers below them first', [
	el('a', { onclick: 'a' }, [el('b', { onclick: 'b' }, [el('c', { onclick: 'c' }, [el('d', { onclick: 'd' })])])])
], [
	['listen', 'b', 'click', 'native-b'], ['on', 'b', 'click', 'managed-b'], ['on', 'b', 'click', 'managed-b-2'], ['listen', 'b', 'click', 'native-b-2'],
	['on', 'a', 'click', 'managed-a'], ['on', 'target', 'click', 'managed-target'], ['on', 'a', 'click', 'capture-a', { capture: true }],
	['fire', 'd', 'click'], ['fire', 'b', 'click']
]);
add('boundary-document', [BOUNDARY], 'managed listeners on the document and the window, outside the mount target, run no delegated handler again', [
	el('a', { onclick: 'a' }, [el('b', { onclick: 'b' })])
], [['on', 'document', 'click', 'managed-document'], ['on', 'window', 'click', 'managed-window'], ['fire', 'b', 'click'], ['fire', 'body', 'click']]);
add('boundary-native-stop', [BOUNDARY], 'after a native listener of the same node stopped propagation, the first managed listener runs only the delegated handler of the innermost node, if it has one', [
	el('a', { onclick: 'a' }, [el('b', { onclick: 'b' }, [el('c', { onclick: 'c' }, [el('d', { onclick: 'd' }, [el('e')])])])])
], [
	['listen', 'b', 'click', 'native-b stop'], ['on', 'b', 'click', 'managed-b'], ['on', 'b', 'click', 'managed-b-2'],
	['fire', 'd', 'click'], ['fire', 'e', 'click'], ['fire', 'c', 'click'], ['fire', 'b', 'click']
]);
add('boundary-throws', [BOUNDARY], 'when a delegated handler throws, the handler of the managed listener that ran it is not called, and that of the next managed listener is', [
	el('a', { onclick: 'a' }, [el('b', { onclick: 'b' }, [el('c', { onclick: 'c throws' }, [el('d', { onclick: 'd' })])])])
], [['on', 'a', 'click', 'managed-a'], ['on', 'a', 'click', 'managed-a-2'], ['fire', 'd', 'click']], true);

add('stop-delegated', [STOP], 'a delegated handler that stops propagation: no managed listener of the node that ran it is called, neither of an ancestor nor of the mount target', [
	el('a', { onclick: 'a stop' }, [el('b', { onclick: 'b' }, [el('c', { onclick: 'c stop' }, [el('d', { onclick: 'd' })]), el('e', { onclick: 'e imm' }), el('f', { onclick: 'f' })])])
], [
	['on', 'b', 'click', 'managed-b'], ['listen', 'b', 'click', 'native-b'], ['on', 'b', 'click', 'managed-b-2'], ['on', 'target', 'click', 'managed-target'], ['listen', 'target', 'click', 'native-target'],
	['fire', 'd', 'click'], ['fire', 'e', 'click'], ['fire', 'f', 'click']
]);
for (const eff of ['stop', 'imm'])
	add(`stop-managed-${eff}`, [STOP], `a managed listener whose handler calls ${eff === 'stop' ? 'stopPropagation(): the other listeners of its node run, also in the capture phase, and nothing else' : 'stopImmediatePropagation(): the listeners added before it have run, those added after it do not run, also in the capture phase'}`, [
		el('a', { onclick: 'a' }, [el('b', { onclick: 'b' }, [el('c', { onclick: 'c' })]), el('x', { onclick: 'x' }, [el('y', { onclick: 'y' })])])
	], [
		['listen', 'b', 'click', 'native-b'], ['on', 'b', 'click', 'managed-b'], ['on', 'b', 'click', `managed-b-2 ${eff}`], ['on', 'b', 'click', 'managed-b-3'], ['listen', 'b', 'click', 'native-b-2'], ['on', 'b', 'click', 'managed-b-4'],
		['on', 'x', 'click', 'capture-x', { capture: true }], ['on', 'x', 'click', `capture-x-2 ${eff}`, { capture: true }], ['on', 'x', 'click', 'capture-x-3', { capture: true }], ['listen', 'x', 'click', 'capture-x-4', { capture: true }], ['on', 'x', 'click', 'managed-x'],
		['on', 'a', 'click', 'managed-a'], ['fire', 'c', 'click'], ['fire', 'y', 'click']
	]);
add('stop-earlier', [STOP, BOUNDARY], 'propagation is stopped by a native listener of the node and again by the delegated handler that its managed listener runs', [
	el('a', { onclick: 'a' }, [el('b', {}, [el('c', { onclick: 'c' }, [el('d', { onclick: 'd stop' }), el('e', { onclick: 'e' })])])])
], [
	['listen', 'b', 'click', 'native-b stop'], ['on', 'b', 'click', 'managed-b'], ['listen', 'b', 'click', 'native-b-2'], ['on', 'b', 'click', 'managed-b-2'],
	['fire', 'd', 'click'], ['fire', 'e', 'click']
]);

add('native-order', [NATIVE], 'delegated handlers run after the native listeners of all nodes below the delegation root, in both phases, except those that a managed listener runs', [
	el('a', { onclick: 'a' }, [el('b', { onclick: 'b' }, [el('c', { onclick: 'c' })]), el('p', { onclick: 'p' }, [el('q', { onclick: 'q' })])])
], [
	['listen', 'a', 'click', 'capture-a', { capture: true }], ['listen', 'a', 'click', 'native-a'], ['listen', 'b', 'click', 'native-b'], ['listen', 'c', 'click', 'native-c'], ['listen', 'c', 'click', 'capture-c', { capture: true }],
	['listen', 'target', 'click', 'native-target'], ['listen', 'target', 'click', 'capture-target', { capture: true }],
	['listen', 'p', 'click', 'native-p'], ['on', 'p', 'click', 'managed-p'], ['listen', 'p', 'click', 'native-p-2'], ['listen', 'q', 'click', 'native-q'],
	['fire', 'c', 'click'], ['fire', 'q', 'click'], ['fire', 'a', 'click']
]);

add('this-attributes', [HTHIS, DTHIS], 'the element is the this value and the event the only argument, for delegated and other types, the capture suffix, function expressions and other expressions, special elements and svelte:element', [
	special('window', { onclick: 'window', onwheel: '=window-wheel' }), special('document', { onclick: '=document', onclickcapture: 'document-capture' }), special('body', { onclick: 'body', ontouchstart: '=body-touch' }),
	el('a', { onclick: '=a', onclickcapture: '=a-capture', onwheel: 'a-wheel', onwheelcapture: '=a-wheel-capture', ontouchstart: 'a-touch' }, [
		el('b', { onclick: 'b', onclickcapture: 'b-capture', onwheel: '=b-wheel', ontouchstart: '=b-touch' }, [el('c', { onclick: '=c', onwheel: '=c-wheel' }, [], 'svelte:element')])
	])
], [
	['fire', 'c', 'click'], ['fire', 'c', 'wheel'], ['fire', 'c', 'touchstart'],
	['set', 'c', 'onclick', null], ['set', 'a', 'onclick', 'a-2'], ['set', 'b', 'onwheel', null], ['set', 'c', 'onwheel', 'c-wheel-2'], ['fire', 'c', 'click'], ['fire', 'c', 'wheel']
]);
add('this-spread', [STHIS, DTHIS], 'the element is the this value and the event the only argument for the handlers of a spread attribute, delegated or not, and after a handler is replaced, removed and added', [
	spr('a', { onclick: 'a', onclickcapture: 'a-capture', onwheel: 'a-wheel' }, [spr('b', { onclick: 'b', onwheel: 'b-wheel', onwheelcapture: 'b-wheel-capture', ontouchstart: 'b-touch' }, [el('c', { onclick: 'c' })])])
], [
	['fire', 'c', 'click'], ['fire', 'c', 'wheel'], ['fire', 'c', 'touchstart'],
	['spread', 'b', 'onclick', 'b-2'], ['spread', 'b', 'onwheel', 'b-wheel-2'], ['spread', 'a', 'onclick', null], ['spread', 'a', 'onwheel', null], ['spread', 'a', 'onwheelcapture', 'a-wheel-capture'],
	['fire', 'c', 'click'], ['fire', 'c', 'wheel']
]);

for (const type of ['touchstart', 'touchmove']) {
	add(`passive-${type}`, [PASSIVE, SPASSIVE], `preventDefault() in handlers of ${type} has no effect in event attributes and in delegated spread event handlers, and has one in a spread event handler with the capture suffix`, [
		el('a', { [`on${type}`]: 'a prevent' }), el('b', { [`on${type}capture`]: 'b prevent' }), el('c', { [`on${type}`]: '=c prevent' }),
		spr('d', { [`on${type}`]: 'd prevent' }), spr('e', { [`on${type}capture`]: 'e prevent' })
	], [...'abcde'].map((n) => /** @type {Step} */ (['fire', n, type])));
	add(`passive-special-${type}`, [PASSIVE], `preventDefault() in handlers of ${type} on svelte:window, svelte:document and svelte:body has no effect, also with the capture suffix`, [
		special('window', { [`on${type}`]: 'window prevent' }), special('document', { [`on${type}capture`]: 'document prevent' }), special('body', { [`on${type}`]: 'body prevent' }), el('a')
	], [['fire', 'a', type]]);
}
add('passive-other', [PASSIVE, SPASSIVE], 'preventDefault() in handlers of other types: the default of the DOM applies, passive only for wheel on the window, the document and the body', [
	special('window', { onwheel: 'window prevent' }), special('body', { onwheelcapture: 'body prevent', ontouchend: 'body-touchend prevent' }),
	el('a', { onwheel: 'a prevent' }), el('b', { onwheelcapture: 'b prevent' }), el('c', { onclick: 'c prevent' }), el('d', { ontouchend: 'd prevent' }), spr('e', { onwheel: 'e prevent' }), spr('f', { onclick: 'f prevent' }), el('g')
], [
	['fire', 'a', 'wheel'], ['fire', 'b', 'wheel'], ['fire', 'c', 'click'], ['fire', 'd', 'touchend'], ['fire', 'e', 'wheel'], ['fire', 'f', 'click'], ['fire', 'g', 'wheel'], ['fire', 'g', 'touchend']
]);
add('passive-on', [PASSIVE, SPASSIVE, BOUNDARY], 'a delegated handler of touchstart that a managed listener of user code runs first runs under the options of that listener', [
	el('a', { ontouchstart: 'a prevent' }, [el('b', {}, [el('c', { ontouchstart: 'c prevent' }), spr('d', { ontouchstart: 'd prevent' })])]),
	el('p', {}, [el('q', { ontouchstart: 'q prevent' })])
], [['on', 'b', 'touchstart', 'managed-b'], ['on', 'p', 'touchstart', 'managed-p', { passive: true }], ['fire', 'c', 'touchstart'], ['fire', 'd', 'touchstart'], ['fire', 'q', 'touchstart'], ['fire', 'a', 'touchstart']]);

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
for (let seed = 1; seed <= 12; seed++) {
	const r = rng(seed * 104729);
	const pick = (/** @type {any[]} */ xs) => xs[Math.floor(r() * xs.length)];
	const type = seed % 3 === 0 ? 'touchstart' : 'click';
	const eff = () => (r() < 0.12 ? ' stop' : r() < 0.06 ? ' imm' : r() < 0.15 ? ' prevent' : '');
	const names = [...'abcdef'];
	/** @param {string[]} ns @returns {El[]} */
	const tree = (ns) => {
		if (!ns.length) return [];
		const [n, ...rest] = ns;
		const cut = r() < 0.7 ? rest.length : Math.floor(r() * (rest.length + 1));
		/** @type {Record<string, Fn>} */
		const on = {};
		if (r() < 0.7) on[`on${type}`] = n + eff();
		if (r() < 0.2) on[`on${type}capture`] = `${n}-capture${r() < 0.3 ? ' prevent' : ''}`;
		const e = r() < 0.3 ? spr(n, on, tree(rest.slice(0, cut))) : el(n, on, tree(rest.slice(0, cut)));
		return [e, ...tree(rest.slice(cut))];
	};
	const els = tree(names);
	/** @type {Step[]} */
	const steps = [];
	// the managed listeners of a touch type are added later than native ones, so only one kind is used for it
	const kinds = type === 'click' ? ['on', 'on', 'listen'] : ['on'];
	for (let i = 1; i <= 6; i++) steps.push([pick(kinds), pick([...names, ...names, 'target', 'document']), type, `listener-${i}${eff()}`, { capture: r() < 0.15 }]);
	for (const n of names.slice(2)) steps.push(['fire', n, type]);
	add(`random-${String(seed).padStart(2, '0')}`, [BOUNDARY, STOP, NATIVE, HTHIS], `random page and listeners (seed ${seed})`, els, steps);
}

// ---- the operations of the model ---------------------------------------------------------------
/** The nodes that exist before the component: the document, the window, `html`, `body` and `main`. */
const FIXED = { document: 0, window: 1, html: 2, body: 3, target: 4 };
/** @param {Fn} s */
const parts = (s) => /** @type {[string, string?]} */ (s.replace('=', '').split(' '));
/** @param {Fn | null} s */
const fn = (s) => {
	if (s === null) return null;
	const [name, eff] = parts(s);
	return { name, ...(eff ? { [eff]: true } : {}) };
};
/** @param {El[]} els @returns {El[]} */
const flat = (els) => els.flatMap((e) => [e, ...flat(e.kids)]);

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
	const create = (/** @type {string} */ n, /** @type {number} */ parent) => {
		id.set(n, size++);
		ops.push(['create'], ['insert', of(n), parent]);
	};
	const content = (/** @type {El[]} */ els, /** @type {number} */ parent) => {
		for (const e of els) {
			if (!e.special) create(e.n, parent);
			for (const [name, f] of Object.entries(e.on ?? {})) {
				let expr = /** @type {any} */ (fn(f));
				if (f.startsWith('=')) {
					expr = exprs.size;
					exprs.set(`${e.n} ${name}`, expr);
					ops.push(['set', expr, fn(f)]);
				}
				ops.push([e.special ? 'special' : 'attr', of(e.n), name, expr]);
			}
			for (const [key, f] of Object.entries(e.spread ?? {})) ops.push(['spread', of(e.n), key, fn(f)]);
			content(e.kids, of(e.n));
		}
	};
	create('html', 0);
	create('body', FIXED.html);
	create('target', FIXED.body);
	ops.push(['mount', FIXED.target]);
	content(c.els, FIXED.target);
	for (const s of c.steps) {
		if (s[0] === 'on' || s[0] === 'listen') ops.push([s[0], of(s[1]), s[2], !!s[4]?.capture, s[4]?.passive ?? null, fn(s[3])]);
		else if (s[0] === 'set') ops.push(['set', exprs.get(`${s[1]} ${s[2]}`), fn(s[3])]);
		else if (s[0] === 'spread') ops.push(['spread', of(s[1]), s[2], fn(s[3])]);
		else ops.push(['dispatch', of(s[1]), s[2], false, true, true]);
	}
	return { steps: ops, names: new Map([...id].map(([n, i]) => [i, n])) };
}

// ---- the Svelte program ------------------------------------------------------------------------
/** @param {any} x */
const q = (x) => JSON.stringify(x);
/** A string literal. @param {string} s */
const str = (s) => (s.includes("'") ? q(s) : `'${s}'`);
/** @param {Fn | null} s */
const made = (s) => (s === null ? 'null' : `fn(${parts(s).map((x) => str(/** @type {string} */ (x))).join(', ')})`);

/** @param {Case} c */
function program(c) {
	const all = flat(c.els);
	/** @param {El[]} els @param {string} indent @returns {string} */
	const markup = (els, indent) =>
		els
			.map((e) => {
				const on = Object.entries(e.on ?? {}).map(([name, f]) => {
					if (f.startsWith('=')) return ` ${name}={values[${str(`${e.n} ${name}`)}]}`;
					const [n, eff] = parts(f);
					return ` ${name}={function (...args) { called('${n}', this, args${eff ? `, '${eff}'` : ''}); }}`;
				});
				if (e.special) return `${indent}<${e.tag}${on.join('')} />\n`;
				const open = `${indent}<${e.tag}${e.tag === 'svelte:element' ? ' this="p"' : ''} data-n="${e.n}"${on.join('')}${e.spread ? ` {...objects.${e.n}}` : ''}>`;
				return e.kids.length ? `${open}\n${markup(e.kids, indent + '\t')}${indent}</${e.tag}>\n` : `${open}${e.n}</${e.tag}>\n`;
			})
			.join('');
	const values = all.flatMap((e) => Object.entries(e.on ?? {}).filter(([, f]) => f.startsWith('=')).map(([name, f]) => `\t\t${str(`${e.n} ${name}`)}: ${made(f)}`));
	const spreads = all.filter((e) => e.spread);
	const objects = spreads.map((e) => `\t\t${e.n}: { ${Object.entries(e.spread ?? {}).map(([k, f]) => `${k}: ${made(f)}`).join(', ')} }`);
	const inline = all.some((e) => Object.values(e.on ?? {}).some((f) => !f.startsWith('=')));
	let script = `\timport { ${inline ? 'called, ' : ''}dispatch, fn } from './calls.js';\n`;
	if (c.steps.some((s) => s[0] === 'on')) script += "\timport { on } from 'svelte/events';\n\n\texport const listen = (node, type, handler, options) => on(node, type, handler, options);\n";
	script += '\n\texport const page = { dispatch, fn };\n';
	if (values.length) script += `\n\tlet values = $state.raw({\n${values.join(',\n')}\n\t});\n`;
	if (c.steps.some((s) => s[0] === 'set')) script += '\texport function set(name, value) {\n\t\tvalues = { ...values, [name]: value };\n\t}\n';
	if (spreads.length) script += `\n\tlet objects = $state.raw({\n${objects.join(',\n')}\n\t});\n`;
	if (c.steps.some((s) => s[0] === 'spread')) script += '\texport function spread(name, key, value) {\n\t\tobjects = { ...objects, [name]: { ...objects[name], [key]: value } };\n\t}\n';
	return `<script>\n${script}</script>\n\n${markup(c.els, '')}`;
}

const CALLS = `// Generated by tools/lean-packages/12-events-02.js. Do not edit: regenerate.
/** The event that is being dispatched. */
let event = null;
export function dispatch(node, e) {
	event = e;
	node.dispatchEvent(e);
	event = null;
	return e.defaultPrevented;
}

const nameOf = (x) =>
	x === event ? 'event' : x === window ? 'window' : x === document ? 'document' : x === document.body ? 'body' : (x?.getAttribute?.('data-n') ?? (x?.localName === 'main' ? 'target' : String(x)));

/** Logs a call with its this value and arguments, and then has the effect \`eff\`. */
export function called(name, self, args, eff) {
	console.log(\`\${name}: this \${nameOf(self)}, arguments [\${args.map(nameOf).join(', ')}]\`);
	if (eff === 'stop') event.stopPropagation();
	if (eff === 'imm') event.stopImmediatePropagation();
	if (eff === 'prevent') event.preventDefault();
	if (eff === 'throws') throw Object.assign(new Error(name), { code: 'event_test_error' });
}

export function fn(name, eff) {
	return function (...args) {
		called(name, this, args, eff);
	};
}
`;

/** @param {Case} c @param {{ calls: [string, number | string, (number | string)[]][], defaultPrevented: boolean }[]} results @param {Map<number, string>} names */
function testBody(c, results, names) {
	/** @type {string[]} */
	const lines = [];
	let fired = 0;
	const node = (/** @type {string} */ n) => (['document', 'window', 'target'].includes(n) ? n : n === 'body' ? 'document.body' : `node('${n}')`);
	const show = (/** @type {number | string} */ v) => (typeof v === 'number' ? names.get(v) : v);
	let dirty = true;
	for (const s of c.steps) {
		if (s[0] === 'fire') {
			// a managed listener for a touch, pointer or wheel type is added in a microtask
			if (dirty) lines.push('flushSync();', 'await Promise.resolve();');
			dirty = false;
			const r = results[fired++];
			lines.push(`assert.equal(dispatch(${node(s[1])}, new window.Event('${s[2]}', { bubbles: true, cancelable: true })), ${r.defaultPrevented}, 'defaultPrevented ${fired}');`);
			const calls = r.calls.map(([n, t, args]) => `\t${str(`${n}: this ${show(t)}, arguments [${args.map(show).join(', ')}]`)}`);
			lines.push(...(calls.length ? ['assert.deepEqual(logs.splice(0), [', ...calls.map((l, i) => (i < calls.length - 1 ? `${l},` : l)), `], 'dispatch ${fired}');`] : [`assert.deepEqual(logs.splice(0), [], 'dispatch ${fired}');`]));
			continue;
		}
		dirty = true;
		if (s[0] === 'set') lines.push(`instance.set(${str(`${s[1]} ${s[2]}`)}, ${made(s[3])});`);
		else if (s[0] === 'spread') lines.push(`instance.spread('${s[1]}', '${s[2]}', ${made(s[3])});`);
		else {
			const opts = s[4] && (s[4].capture || s[4].passive !== undefined) ? `, { ${Object.entries(s[4]).filter(([, v]) => v).map(([k, v]) => `${k}: ${v}`).join(', ')} }` : '';
			lines.push(`cleanup.push(${s[0] === 'on' ? 'instance.' : ''}listen(${node(s[1])}, '${s[2]}', ${made(s[3])}${opts}));`);
		}
	}
	const has = (/** @type {string} */ t) => lines.some((l) => l.includes(t));
	const native = c.steps.some((s) => s[0] === 'listen');
	const listeners = has('cleanup.push');
	const body = [
		`const { dispatch${has('fn(') ? ', fn' : ''} } = instance.page;`,
		...(has('node(') ? ["const node = (/** @type {string} */ n) => target.querySelector(`[data-n=\"${n}\"]`);"] : []),
		...(listeners ? ['/** @type {(() => void)[]} */', 'const cleanup = [];'] : []),
		...(native ? ['const listen = (node, type, fn, options) => {', '\tnode.addEventListener(type, fn, options);', '\treturn () => node.removeEventListener(type, fn, options);', '};'] : []),
		...(listeners ? ['try {', ...lines.map((l) => '\t' + l), '} finally {', '\tfor (const f of cleanup) f();', '}'] : lines)
	];
	const args = ['target', 'assert', 'logs', 'window', ...(has('document') ? ['document'] : []), 'flushSync', 'instance'];
	return `\tasync test({ ${args.join(', ')} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}\n`;
}

// ---- output ------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
let dispatches = 0;
let calls = 0;
for (const c of cases) {
	const { steps, names } = toModel(c);
	const out = JSON.parse(execFileSync(BIN, ['event-page'], { input: q({ top: [FIXED.html, FIXED.body], steps }), encoding: 'utf8' }));
	dispatches += out.dispatches.length;
	calls += out.dispatches.flatMap((/** @type {any} */ d) => d.calls).length;
	files.set(`${c.name}/main.svelte`, program(c));
	files.set(`${c.name}/calls.js`, CALLS);
	const body = testBody(c, out.dispatches, names);
	files.set(
		`${c.name}/test.js`,
		'// Generated by tools/lean-packages/12-events-02.js from the Lean model of the listeners of a page\n' +
			'// (formal/lean/SvelteRender/Pkg12Events02*.lean, Annex D). Do not edit: regenerate.\n' +
			"import { defineTest } from '#harness';\n\n" +
			`export default defineTest({\n\tspec: ${q(c.spec)},\n` +
			`\tdescription: ${q(`${c.what} (generated from the Lean model; client only: the events of the test do not depend on how the component was created)`)},\n` +
			`\tkind: 'runtime',\n\tmodes: ['client'],\n${c.throws ? "\truntimeError: 'event_test_error',\n" : ''}\tcompileOptions: { runes: true },\n\n${body}});\n`
	);
}
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');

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
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(q({ tests: cases.length, dispatches, calls }));
}
