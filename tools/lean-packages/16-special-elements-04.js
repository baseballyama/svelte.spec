#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-04) for the listeners, actions,
 * attachments and `bind:this` of `svelte:window`, `svelte:document` and `svelte:body` from the Lean model
 * (formal/lean/SvelteRender/Pkg16SpecialElements04*.lean, `svelte-model special-elements`).
 *
 * A test shows and hides components that contain these elements, changes the values that their attributes and
 * directives refer to, and dispatches events. It checks
 * - for each dispatch the calls in order, each with its this value, its arguments, and the phase in which
 *   its listener is invoked;
 * - after each change the calls of actions, attachments and their cleanup functions, with their arguments;
 * - the values of the variables that `bind:this` assigns.
 *
 *   node tools/lean-packages/16-special-elements-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-16-special-elements-04';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const W = 'svelte-window.event';
const D = 'svelte-document.event';
const B = 'svelte-body.event';
const CURRENT = `${W}.current-handler`;
const CAPTURE = `${W}.capture`;
const NON_BUBBLING = `${B}.non-bubbling`;
const TEARDOWN = [W, D, B].map((x) => `${x}.teardown`);
const ACTION = ['window', 'document', 'body'].map((x) => `svelte-${x}.action`);
const THIS = ['svelte-document.bind-this', 'svelte-body.bind-this'];
const IGNORED = 'svelte-window.class-directive-ignored';

/**
 * A function that logs its calls; `cleanup` is the name of the function that it returns, `stop` tells that it
 * calls stopPropagation.
 * @typedef {{ fn: string, cleanup?: string, stop?: boolean }} Fn
 * @typedef {Fn | string | boolean | null | undefined} Value
 */
/**
 * An item of a start tag. The expression of an event attribute or attach tag is a function expression or the
 * name of a variable; an action and its parameter are variables. The value of a class or style directive is a
 * call of a function or the name of a variable.
 * @typedef {['event', string, Fn | string] | ['action', string, string?] | ['attach', Fn | string] | ['bindThis', string] | ['class' | 'style', string, Fn | string]} Item
 * @typedef {'window' | 'document' | 'body'} Host
 * @typedef {[Host, Item[]][]} Comp
 */
/**
 * `show` and `hide`: a component; `set`: a variable; `listen`: user code calls `addEventListener` on a node,
 * with a fourth element in the capture phase; `fire`: an event of a type on a node, that bubbles unless
 * `false` follows; `value`: a variable; `attributes`: those of the document element and the body; `newBody`: user code gives
 * the document another body element, which gets the mount target; the nodes `body` and `old body`.
 * @typedef {['show' | 'hide', string] | ['set', string, Value] | ['listen', string, string, boolean?] | ['fire', string, string, boolean?] | ['value', string] | ['attributes'] | ['newBody']} Step
 * @typedef {{ name: string, spec: string[], what: string, comps: Record<string, Comp>, steps: Step[] }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} what @param {Record<string, Comp>} comps @param {Step[]} steps */
const add = (name, spec, what, comps, steps) => cases.push({ name, spec, what, comps, steps });
/** @param {string} fn @param {boolean} [stop] @returns {Fn} */
const f = (fn, stop) => (stop ? { fn, stop } : { fn });
/** A function that returns a cleanup function. @param {string} fn @returns {Fn} */
const c = (fn) => ({ fn, cleanup: `${fn} cleanup` });
/** The event attributes `names`. @param {string} n @param {string[]} names @returns {Item[]} */
const on = (n, names) => names.map((name) => ['event', name, f(`${n} ${name}`)]);
/** @type {Host[]} */
const HOSTS = ['window', 'document', 'body'];

// ---- directed cases ----------------------------------------------------------------------------
const NAMES = ['onclick', 'onclickcapture', 'onmouseenter', 'onmouseleave', 'onwheel', 'ontouchstartcapture', 'onmyevent'];
for (const h of HOSTS) {
	const req = { window: W, document: D, body: B }[h];
	add(h, [req, ...(h === 'body' ? [NON_BUBBLING] : []), ...(h === 'window' ? [CAPTURE] : []), `${req}.teardown`],
		`the event attributes of svelte:${h}: their listeners are on the ${h === 'body' ? 'body element' : `${h} object`}, for bubbling events and for events that do not bubble, also of event types that are delegated for regular elements, and are removed with the component`, {
		A: [[h, on(h, NAMES)]]
	}, [
		['listen', 'body', 'click'], ['listen', 'document', 'click'], ['listen', 'window', 'click'], ['show', 'A'],
		...HOSTS.flatMap((n) => /** @type {Step[]} */ ([['fire', n, 'click'], ['fire', n, 'click', false], ['fire', n, 'mouseenter', false], ['fire', n, 'mouseleave', false], ['fire', n, 'myevent', false]])),
		['fire', 'b', 'click'], ['fire', 'b', 'mouseenter', false], ['fire', 'b', 'wheel'], ['fire', 'b', 'touchstart'], ['fire', 'b', 'touchstart', false], ['fire', 'b', 'other'],
		['hide', 'A'], ...['click', 'mouseenter', 'wheel', 'touchstart', 'myevent'].map((t) => /** @type {Step} */ (['fire', h, t])), ['fire', 'b', 'click']
	]);
}
add('capture', [CAPTURE], 'the handlers of svelte:window with the capture suffix run before all listeners of other nodes, also those that were added before in the capture phase, and can stop the event', {
	A: [['window', [['event', 'onclickcapture', 'h'], ...on('window', ['onclick', 'onmyeventcapture'])]], ['document', on('document', ['onclickcapture', 'onclick'])]]
}, [
	['set', 'h', f('h')], ...['document', 'body', 'b'].flatMap((n) => /** @type {Step[]} */ ([['listen', n, 'click', true], ['listen', n, 'myevent', true], ['listen', n, 'click']])),
	['show', 'A'], ['fire', 'b', 'click'], ['fire', 'b', 'click', false], ['fire', 'b', 'myevent'], ['set', 'h', f('stop', true)], ['fire', 'b', 'click'], ['fire', 'window', 'click']
]);
add('current-handler', [CURRENT, W, D, B], 'the handler that an event calls is the value that the expression has at that time; undefined and null are ignored', {
	A: HOSTS.map((h) => [h, [['event', 'onclick', h], ['event', 'onmyeventcapture', 'h']]])
}, [
	['show', 'A'], ['fire', 'b', 'click'], ['fire', 'b', 'myevent'],
	['set', 'window', f('w1')], ['set', 'document', f('d1')], ['set', 'body', null], ['set', 'h', f('h1')], ['fire', 'b', 'click'], ['fire', 'b', 'myevent'],
	['set', 'window', f('w2')], ['set', 'document', null], ['set', 'body', f('b2')], ['set', 'h', f('h2')], ['fire', 'b', 'click'], ['fire', 'b', 'myevent'],
	['set', 'window', null], ['set', 'document', f('d3')], ['set', 'h', undefined], ['fire', 'b', 'click'], ['fire', 'b', 'myevent'], ['fire', 'window', 'click']
]);
add('two-instances', [...TEARDOWN], 'two components with the same event attributes and the same handlers: hiding one removes its listeners only, and a component that is shown again has listeners again', {
	A: HOSTS.map((h) => [h, [['event', 'onclick', 'h'], ['event', 'ontouchstart', 'h'], ...on(`A ${h}`, ['onmyeventcapture'])]]),
	B: HOSTS.map((h) => [h, [['event', 'onclick', 'h'], ['event', 'ontouchstart', 'h'], ...on(`B ${h}`, ['onmyeventcapture'])]])
}, [
	['set', 'h', f('h')], ['show', 'A'], ['show', 'B'], ['fire', 'b', 'click'], ['fire', 'b', 'touchstart'], ['fire', 'b', 'myevent'],
	['hide', 'A'], ['fire', 'b', 'click'], ['fire', 'b', 'touchstart'], ['fire', 'b', 'myevent'], ['hide', 'B'], ['fire', 'b', 'click'], ['fire', 'b', 'touchstart'], ['fire', 'b', 'myevent'],
	['show', 'A'], ['hide', 'A'], ['fire', 'b', 'touchstart'], ['show', 'A'], ['fire', 'b', 'click'], ['fire', 'b', 'touchstart']
]);
for (const h of HOSTS)
	add(`directives-${h}`, [`svelte-${h}.action`], `actions and attachments of svelte:${h} are called once with the ${h === 'body' ? 'body element' : `${h} object`}, in source order, and their destroy and cleanup functions when the component is destroyed; an attachment that changes is cleaned up and called again`, {
		A: [[h, [['action', 'act'], ['attach', 'x'], ['action', 'with', 'p'], ['attach', c('inline')], ['action', 'plain', 'p']]]]
	}, [
		['set', 'act', c('act')], ['set', 'with', c('with')], ['set', 'plain', f('plain')], ['set', 'p', 'one'], ['set', 'x', c('x1')],
		['show', 'A'], ['set', 'x', c('x2')], ['set', 'p', 'two'], ['set', 'act', c('act2')], ['set', 'x', null], ['set', 'x', f('x3')], ['set', 'x', c('x4')], ['hide', 'A'], ['set', 'x', c('x5')],
		['show', 'A'], ['hide', 'A']
	]);
add('bind-this', [...THIS, ...ACTION], 'bind:this of the three elements gives the document, document.body and the window, in source order with an action that reads the variable; when the component is destroyed the variable is null, unless it has another value', {
	A: [['document', [['bindThis', 'doc'], ['action', 'act', 'doc']]], ['body', [['action', 'act', 'body'], ['bindThis', 'body']]], ['window', [['bindThis', 'win']]]]
}, [
	['set', 'act', f('act')], ['show', 'A'], ['value', 'doc'], ['value', 'body'], ['value', 'win'], ['hide', 'A'], ['value', 'doc'], ['value', 'body'], ['value', 'win'],
	['show', 'A'], ['set', 'body', 'other'], ['value', 'doc'], ['hide', 'A'], ['value', 'doc'], ['value', 'body'], ['value', 'win']
]);
add('class-style', [IGNORED], 'class: and style: directives on the three elements are accepted, next to event attributes and other directives, and have no effect: no attribute changes, and a call in their value is not observed', {
	A: HOSTS.map((h) => [h, [['class', 'c', 'v'], ['event', 'onclick', 'h'], ['style', 'color', 'v'], ['attach', 'x'], ['class', 'd', f('d')], ['style', '--e', 'v'], ['style', '--f', f('f')]]])
}, [
	['set', 'h', f('h')], ['set', 'v', 'red'], ['set', 'x', c('x')], ['attributes'], ['show', 'A'], ['attributes'], ['fire', 'b', 'click'], ['set', 'v', false], ['attributes'], ['set', 'v', 'blue'], ['attributes'], ['hide', 'A'], ['attributes'], ['fire', 'b', 'click']
]);

add('new-body', [B, `${B}.teardown`, 'svelte-body.action', 'svelte-body.bind-this'], 'the target of svelte:body is document.body at the time when the element is instantiated: when the document gets another body element, a component that is shown keeps the old one, and a component that is shown later gets the new one', {
	A: [['body', [...on('A', ['onclick', 'onmyeventcapture']), ['attach', 'x'], ['action', 'act'], ['bindThis', 'a']]]],
	B: [['body', [...on('B', ['onclick', 'onmyeventcapture']), ['attach', 'x'], ['action', 'act'], ['bindThis', 'c']]]]
}, [
	['set', 'x', c('x1')], ['set', 'act', c('act')], ['show', 'A'], ['value', 'a'], ['fire', 'b', 'click'],
	['newBody'], ['value', 'a'], ['fire', 'b', 'click'], ['fire', 'body', 'myevent', false], ['fire', 'old body', 'click'], ['fire', 'old body', 'myevent', false],
	['set', 'x', c('x2')], ['show', 'B'], ['value', 'c'], ['fire', 'b', 'click'], ['fire', 'body', 'myevent', false], ['fire', 'old body', 'click'],
	['hide', 'A'], ['value', 'a'], ['value', 'c'], ['fire', 'old body', 'click'], ['fire', 'old body', 'myevent', false], ['fire', 'b', 'click'],
	['hide', 'B'], ['value', 'c'], ['fire', 'body', 'click'], ['fire', 'b', 'click']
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
for (let seed = 1; seed <= 4; seed++) {
	const r = rng(seed * 104729);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[Math.floor(r() * xs.length)];
	const types = ['click', 'touchmove', 'mouseenter', 'myevent'];
	/** @param {string} n @returns {Comp} */
	const comp = (n) => HOSTS.filter(() => r() < 0.8).map((h) => {
		/** @type {Item[]} */
		const items = [];
		for (const t of types) for (const s of ['', 'capture']) if (r() < 0.4) items.push(['event', `on${t}${s}`, r() < 0.6 ? pick(['h', 'i']) : f(`${n} ${h} ${t}${s}`, r() < 0.1)]);
		if (r() < 0.6) items.splice(Math.floor(r() * items.length), 0, ['attach', pick(['x', 'h'])]);
		if (r() < 0.6) items.splice(Math.floor(r() * items.length), 0, ['action', 'act', pick(['p', 'x'])]);
		return [h, items];
	});
	/** @type {Step[]} */
	const steps = [['set', 'h', c('h1')], ['set', 'i', f('i1')], ['set', 'x', c('x1')], ['set', 'act', c('act')], ['set', 'p', 'one'], ['listen', pick(['b', 'body', 'document']), 'click', r() < 0.5], ['show', 'A'], ['show', 'B']];
	const shown = new Set('AB');
	for (let i = 2; i < 14; i++) {
		const k = r();
		// a component that is shown again gets a new instance: A is only shown before B, so that the instances have the order of the components
		if (k < 0.3) {
			const n = shown.has('B') ? 'B' : shown.has('A') ? 'A' : null;
			if (n) (shown.delete(n), steps.push(['hide', n]));
			else (shown.add('A'), steps.push(['show', 'A']));
		} else if (k < 0.6) steps.push(['set', pick(['h', 'i', 'x']), r() < 0.25 ? pick([null, undefined]) : c(`v${i}`)]);
		for (const t of types) if (r() < 0.5) steps.push(['fire', pick(['b', 'a', ...HOSTS]), t, r() < 0.8]);
	}
	add(`random-${seed}`, [W, D, B, CURRENT, ...TEARDOWN, ...ACTION], `random components with event attributes, actions and attachments on the three elements (seed ${seed})`, { A: comp('A'), B: comp('B') }, steps);
}

// ---- the operations of the model ---------------------------------------------------------------
/** The nodes: the document, the window, `html`, `body`, `main`, and the elements a and b in it. */
const NODES = ['document', 'window', 'html', 'body', 'target', 'a', 'b'];
/** The nodes after the step `newBody`. */
const NEW_NODES = NODES.with(3, 'old body').concat('body');
/** @param {any} x */
const q = (x) => JSON.stringify(x);
/** @param {Fn} v */
const func = (v) => ({ name: v.fn, ...(v.cleanup ? { cleanup: v.cleanup } : {}), ...(v.stop ? { stop: true } : {}) });
/** @param {Value} v */
const json = (v) => (v === undefined ? { undefined: true } : v !== null && typeof v === 'object' ? func(v) : v);

/** Runs the model: the result of each step of the case. @param {Case} x @returns {any[]} */
function run(x) {
	/** @type {Map<string, number>} */
	const vars = new Map();
	const variable = (/** @type {string} */ n) => {
		if (!vars.has(n)) vars.set(n, vars.size);
		return vars.get(n);
	};
	const expr = (/** @type {Fn | string} */ e) => (typeof e === 'string' ? variable(e) : func(e));
	const item = (/** @type {Item} */ i) =>
		i[0] === 'action' ? ['action', variable(i[1]), i[2] === undefined ? null : variable(i[2])]
			: i[0] === 'attach' ? ['attach', expr(i[1])]
				: i[0] === 'bindThis' ? ['bindThis', variable(i[1])]
					: i[0] === 'event' ? ['event', i[1], expr(i[2])]
						: [i[0], i[1], typeof i[2] === 'string' ? variable(i[2]) : { call: func(i[2]) }];
	let nodes = NODES;
	const id = (/** @type {string} */ n) => {
		if (!nodes.includes(n)) throw new Error(`${x.name}: no node ${n}`);
		return nodes.indexOf(n);
	};
	/** @type {any[]} */
	const steps = [];
	for (const [k, p] of [[2, 0], [3, 2], [4, 3]]) steps.push(['create'], ['insert', k, p]);
	steps.push(['body', id('body')], ['root', id('target')]);
	for (const [k, p] of [[5, 4], [6, 5]]) steps.push(['create'], ['attr', k, 'onclick', { name: `${NODES[k]} onclick` }], ['insert', k, p]);
	/** @type {Map<string, number>} */
	const instance = new Map();
	let instances = 0;
	for (const s of x.steps) {
		if (s[0] === 'show') {
			instance.set(s[1], instances++);
			steps.push(['mount', x.comps[s[1]].map(([h, items]) => [h, items.map(item)])], ['flush'], ['log']);
		} else if (s[0] === 'hide') steps.push(['destroy', instance.get(s[1])], ['flush'], ['log']);
		else if (s[0] === 'set') steps.push(['set', variable(s[1]), json(s[2])], ['flush'], ['log']);
		else if (s[0] === 'listen') steps.push(['listen', id(s[1]), s[2], !!s[3], { name: `native ${s[1]}` }]);
		else if (s[0] === 'fire') steps.push(['dispatch', id(s[1]), s[2], s[3] ?? true]);
		else if (s[0] === 'value') steps.push(['value', variable(s[1])]);
		else if (s[0] === 'newBody') {
			nodes = NEW_NODES;
			steps.push(['create'], ['remove', id('old body')], ['insert', id('body'), id('html')], ['remove', id('target')], ['insert', id('target'), id('body')], ['body', id('body')]);
		}
	}
	return JSON.parse(execFileSync(BIN, ['special-elements'], { input: q({ top: [2, 3], steps }), encoding: 'utf8' })).results;
}

// ---- the Svelte program ------------------------------------------------------------------------
/** A string literal. @param {string} s */
const str = (s) => `'${s}'`;
/** @param {Value} v */
const made = (v) => (v !== null && typeof v === 'object' ? `fn(${str(v.fn)}${v.cleanup || v.stop ? `, { ${[v.cleanup ? `cleanup: ${str(v.cleanup)}` : '', v.stop ? 'stop: true' : ''].filter(Boolean).join(', ')} }` : ''})` : typeof v === 'string' ? str(v) : String(v));

/** @param {Comp} comp */
function component(comp) {
	/** @type {string[]} */
	const inline = [];
	const expr = (/** @type {Fn | string} */ e) => {
		if (typeof e === 'string') return `values.${e}`;
		inline.push(`\tconst f${inline.length} = ${made(e)};\n`);
		return `f${inline.length - 1}`;
	};
	const items = comp.map(([h, items]) => `<svelte:${h}\n${items.map((i) =>
		`\t${i[0] === 'event' ? `${i[1]}={${expr(i[2])}}`
			: i[0] === 'action' ? `use:values.${i[1]}${i[2] === undefined ? '' : `={values.${i[2]}}`}`
				: i[0] === 'attach' ? `{@attach ${expr(i[1])}}`
					: i[0] === 'bindThis' ? `bind:this={values.${i[1]}}`
						: `${i[0]}:${i[1]}={${expr(i[2])}${typeof i[2] === 'string' ? '' : '()'}}`}\n`).join('')}/>\n`).join('');
	const names = [...(inline.length ? ['fn'] : []), ...(items.includes('values.') ? ['values'] : [])];
	return `<script>\n\timport { ${names.join(', ')} } from './page.svelte.js';\n${inline.length ? '\n' : ''}${inline.join('')}</script>\n\n${items}`;
}

/** @param {Case} x */
const program = (x) =>
	`<script>\n\timport { events, log, show } from './page.svelte.js';\n${Object.keys(x.comps).map((n) => `\timport ${n} from './${n}.svelte';\n`).join('')}\n\texport const page = events;\n</script>\n\n` +
	Object.keys(x.comps).map((n) => `{#if show.${n}}<${n} />{/if}\n`).join('') +
	"\n<div data-n=\"a\" onclick={function (...args) { log('a onclick', this, args); }}>\n\t<div data-n=\"b\" onclick={function (...args) { log('b onclick', this, args); }}></div>\n</div>\n";

const PAGE = `// Generated by tools/lean-packages/16-special-elements-04.js. Do not edit: regenerate.
/** The values that the attributes and directives of the components refer to, and the components shown. */
export const values = $state({});
export const show = $state({});

/** The event that is being dispatched, and the calls. */
let event = null;
let calls = [];

/** The body element that the document had before \`newBody\`. */
let old_body = null;

/** The name of a value. */
function name(value) {
	if (value === window) return 'window';
	if (value === document) return 'document';
	if (value === document.body) return 'body';
	if (value === old_body && value) return 'old body';
	if (value === event && event) return 'event';
	if (typeof value === 'function') return \`function \${value.id}\`;
	return value instanceof Element ? value.dataset.n : typeof value === 'string' ? JSON.stringify(value) : String(value);
}

/** Records a call; for a handler with its this value and the phase in which its listener is invoked. */
export function log(fn, that, args) {
	const phase = event && ['none', 'capturing', 'at target', 'bubbling'][event.eventPhase];
	calls.push(\`\${fn}(\${args.map(name).join(', ')})\${event ? \` on \${name(that)}, \${phase}\` : ''}\`);
}

/** The calls since the last time. */
function take() {
	const result = calls;
	calls = [];
	return result;
}

/** A function that records its calls. It returns \`cleanup\`, for an attachment, which is its own destroy method, for an action. */
export function fn(name, { cleanup, stop } = {}) {
	const result = function (...args) {
		log(name, this, args);
		if (stop) event.stopPropagation();
		if (!cleanup) return;
		const end = () => void calls.push(cleanup);
		return Object.assign(end, { destroy: end });
	};
	return Object.assign(result, { id: name });
}

export const events = {
	fn,
	take,
	show: (name, value) => void (show[name] = value),
	set: (name, value) => void (values[name] = value),
	value: (key) => name(values[key]),
	/** Dispatches an event and returns the calls. */
	fire(node, type, bubbles = true) {
		event = new Event(type, { bubbles, cancelable: true });
		node.dispatchEvent(event);
		event = null;
		return take();
	},
	/** Gives the document another body element, which gets the mount target. */
	newBody(target) {
		old_body = document.body;
		document.body = document.createElement('body');
		document.body.append(target);
		return old_body;
	},
	attributes: () => [document.documentElement, document.body].flatMap((e) => [...e.attributes].map((a) => \`\${a.name}="\${a.value}"\`))
};
`;

/** The names of the values that the program logs. @param {any} v @param {string[]} nodes */
const nameOf = (v, nodes) => (v === null || typeof v !== 'object' ? (typeof v === 'string' ? q(v) : String(v)) : 'node' in v ? nodes[v.node] : 'name' in v ? `function ${v.name}` : 'undefined');

/** @param {Case} x @param {any[]} results */
function testBody(x, results) {
	/** @type {string[]} */
	const lines = [];
	let k = 0;
	let nodes = NODES;
	const shown = (/** @type {any} */ v) => nameOf(v, nodes);
	const node = (/** @type {string} */ n) => (n === 'old body' ? 'oldBody' : ['document', 'window'].includes(n) ? n : n === 'body' ? 'document.body' : `node('${n}')`);
	/** @param {string} head @param {string[]} items @param {string} label */
	const equal = (head, items, label) => {
		const one = `assert.deepEqual(${head}, [${items.map(str).join(', ')}], ${str(label)});`;
		if (one.length < 150) lines.push(one);
		else lines.push(`assert.deepEqual(${head}, [`, ...items.map((s, j) => `\t${str(s)}${j < items.length - 1 ? ',' : ''}`), `], ${str(label)});`);
	};
	let waiting = false; // a listener for a touch or wheel type is added in a microtask
	let initial = true; // nothing is shown yet, so the values are set without checks
	x.steps.forEach((s, n) => {
		if (s[0] === 'listen') lines.push(`${node(s[1])}.addEventListener('${s[2]}', page.fn('native ${s[1]}')${s[3] ? ', true' : ''});`);
		else if (s[0] === 'newBody') {
			nodes = NEW_NODES;
			lines.push('const oldBody = page.newBody(target);');
		} else if (s[0] === 'attributes') lines.push(`assert.deepEqual(page.attributes(), attributes, 'attributes after step ${n}');`);
		else if (s[0] === 'value') lines.push(`assert.equal(page.value('${s[1]}'), ${str(shown(results[k++]))}, '${s[1]} after step ${n}');`);
		else if (s[0] === 'fire') {
			if (waiting) lines.push('await Promise.resolve();');
			waiting = false;
			const want = results[k++].map((/** @type {any[]} */ [fn, self, args, at, capture]) =>
				`${fn}(${args.map((/** @type {any} */ a) => (a === 'event' ? a : shown(a))).join(', ')}) on ${shown(self)}, ${at === nodes.indexOf(s[1]) ? 'at target' : capture ? 'capturing' : 'bubbling'}`);
			equal(`page.fire(${node(s[1])}, '${s[2]}'${s[3] === false ? ', false' : ''})`, want, `step ${n}: ${s[2]} on ${s[1]}${s[3] === false ? ', not bubbling' : ''}`);
		} else {
			const want = results[k++].map((/** @type {any[]} */ [fn, args]) => (args ? `${fn}(${args.map(shown).join(', ')})` : fn));
			if (s[0] === 'set') lines.push(`page.set('${s[1]}', ${made(s[2]).replace('fn(', 'page.fn(')});`);
			else lines.push(`page.show('${s[1]}', ${s[0] === 'show'});`);
			if (s[0] === 'show') (waiting = true), (initial = false);
			if (initial) {
				if (want.length) throw new Error(`${x.name}: calls before the first component`);
				return;
			}
			lines.push('flushSync();');
			equal('page.take()', want, `step ${n}: ${s[0]} ${s[1]}`);
		}
	});
	const has = (/** @type {string} */ t) => lines.some((l) => l.includes(t));
	const body = [
		'const { page } = instance;',
		...(has('node(') ? ['const node = (/** @type {string} */ n) => target.querySelector(`[data-n="${n}"]`);'] : []),
		...(has('attributes') ? ['const attributes = page.attributes();'] : []),
		...lines
	];
	const args = [...(has('node(') || has('(target)') ? ['target'] : []), 'assert', ...(has('document.') || has('(document') ? ['document'] : []), ...(has('(window') || has('window.') ? ['window'] : []), 'flushSync', 'instance'];
	return `\t${has('await') ? 'async ' : ''}test({ ${args.join(', ')} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}\n`;
}

// ---- output ------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
let results = 0;
for (const x of cases) {
	const out = run(x);
	results += out.length;
	files.set(`${x.name}/main.svelte`, program(x));
	files.set(`${x.name}/page.svelte.js`, PAGE);
	for (const [n, comp] of Object.entries(x.comps)) files.set(`${x.name}/${n}.svelte`, component(comp));
	files.set(
		`${x.name}/test.js`,
		'// Generated by tools/lean-packages/16-special-elements-04.js from the Lean model of the special elements\n' +
			'// (formal/lean/SvelteRender/Pkg16SpecialElements04*.lean, Annex D). Do not edit: regenerate.\n' +
			"import { defineTest } from '#harness';\n\n" +
			`export default defineTest({\n\tspec: ${q(x.spec)},\n` +
			`\tdescription: ${q(`${x.what} (generated from the Lean model; client only: the components are shown after the page was created)`)},\n` +
			`\tkind: 'runtime',\n\tisolate: true, // listeners of other tests on the window and the document\n\tmodes: ['client'],\n\tcompileOptions: { runes: true },\n\n${testBody(x, out)}});\n`
	);
}
if (new Set(cases.map((x) => x.name)).size !== cases.length) throw new Error('two cases have the same name');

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
	console.log(q({ tests: cases.length, results }));
}
