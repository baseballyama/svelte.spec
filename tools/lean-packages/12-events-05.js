#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-12-events-05) for the times at which the listeners
 * of event attributes are added and removed (chapter 12), from the Lean model of a page of mounted
 * components (formal/lean/SvelteRender/Pkg12Events05*.lean, `svelte-model event-timing`):
 *
 * - before-actions-*: events that actions and attachments dispatch on their element
 *   (event.attach.before-actions);
 * - after-bindings-*: the state that handlers see after a binding (event.attach.after-bindings);
 * - timing-*: events after a mount or an update and a Flush, or a microtask checkpoint
 *   (event.attach.timing, event.managed.pointer-timing);
 * - teardown-*: events after the destruction of media elements and special elements
 *   (event.attach.teardown-media);
 * - on-*: listeners that `on` adds and removes (event.managed.pointer-timing);
 * - parent-first-*: the order of the handlers of special elements (event.special.parent-first);
 * - failed-*, recover: `mount` and `hydrate` that throw, and a hydration mismatch
 *   (event.special.failed-mount-teardown);
 * - random-*: random programs.
 *
 * An implementation may delay the listeners of some types. The generator runs the model with and without
 * the delay and fails if the expected calls differ: a test never depends on the choice.
 *
 *   node tools/lean-packages/12-events-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-12-events-05';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const ACTIONS = 'event.attach.before-actions';
const BINDINGS = 'event.attach.after-bindings';
const TIMING = 'event.attach.timing';
const MEDIA = 'event.attach.teardown-media';
const POINTER = 'event.managed.pointer-timing';
const PARENT = 'event.special.parent-first';
const FAILED = 'event.special.failed-mount-teardown';

// ---- programs ----------------------------------------------------------------------------------
/**
 * An event attribute: its name, the number that its handler logs, whether it stops propagation.
 * @typedef {{ name: string, lab: number, stop?: boolean, imm?: boolean }} Attr
 * @typedef {['fire', string, boolean] | ['on', string, boolean, number]} Act
 * `as`: the event attributes are written in a spread attribute.
 * @typedef {{ key: number, media: boolean, attrs: Attr[], binds: { types: string[], sig: number }[], acts: Act[], as?: 'spread' }} El
 * @typedef {['el', El, Node[]] | ['special', string, Attr[]] | ['comp', boolean, Node[]] | ['if', number, Node[], Node[]] | ['fail'] | ['mismatch']} Node
 * @typedef {string | number} Target
 * @typedef {['host', number] | ['mount', Node[], Target] | ['hydrate', Node[], Target, string] | ['unmount', number] | ['set', number, boolean] | ['microtask'] | ['flush'] | ['fire', Target, string, boolean, boolean?] | ['on', Target, string, boolean, number] | ['off', number]} Step
 * @typedef {{ name: string, spec: string[], what: string, steps: Step[], warnings?: string[] }} Case
 */
let label = 0;
/** Event attributes with new labels; `!` at the end of a name: the handler stops propagation. @param {string[]} names @returns {Attr[]} */
const attrs = (names) => names.map((n) => (n.endsWith('!') ? { name: n.slice(0, -1), lab: ++label, stop: true } : { name: n, lab: ++label }));
/** @param {number} key @param {string[]} names @param {Node[]} [kids] @param {Partial<El>} [more] @returns {Node} */
const el = (key, names, kids = [], more = {}) => ['el', { key, media: false, attrs: attrs(names), binds: [], acts: [], ...more }, kids];
/** @param {number} key @param {string[]} names @param {Partial<El>} [more] @returns {Node} */
const media = (key, names, more = {}) => el(key, names, [], { media: true, ...more });
/** @param {'window' | 'document' | 'body'} o @param {string[]} names @returns {Node} */
const special = (o, names) => ['special', o, attrs(names)];
/** @param {Node[]} body @returns {Node} */
const comp = (...body) => ['comp', false, body];
/** A component whose script throws. @type {Node} */
const boom = ['comp', true, []];
/** @param {number} s @param {Node[]} a @param {Node[]} [b] @returns {Node} */
const when = (s, a, b = []) => ['if', s, a, b];
/** @param {string} t @param {boolean} [bubbles] @returns {Act} */
const act = (t, bubbles = true) => ['fire', t, bubbles];
/** @param {Target} tg @param {string[]} types @param {boolean} [bubbles] @returns {Step[]} */
const fires = (tg, types, bubbles = true) => types.map((t) => ['fire', tg, t, bubbles]);
/** @type {Step} */
const flush = ['flush'];
/** @type {Step} */
const micro = ['microtask'];
/** The usual start: a host element with the key 100 and a component in it. @param {Node[]} body @returns {Step[]} */
const start = (...body) => [['host', 100], ['mount', body, 100], flush];

/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} what @param {() => Step[]} steps @param {string[]} [warnings] */
function add(name, spec, what, steps, warnings) {
	label = 0;
	cases.push({ name, spec, what, steps: steps(), warnings });
}

// ---- before-actions ----------------------------------------------------------------------------
for (const as of /** @type {const} */ ([undefined, 'spread']))
	add(`before-actions${as ? '-spread' : ''}`, [ACTIONS], `events that an action or attachment dispatches during its setup reach the handlers of the ${as ? 'spread event handlers' : 'event attributes'} of its element and of its ancestors, for delegated types, other types and the capture phase, after a mount and after an update`, () => [
		...start(
			el(1, ['onclickcapture', 'onmyevent'], [
				el(2, ['onclick', 'onclickcapture', 'onmyevent', 'onscroll'], [], { as, acts: [act('click'), act('myevent'), act('scroll', false), act('other')] }),
				comp(el(3, ['onclick!', 'onfocus'], [], { as, acts: [act('focus', false), act('click')] })),
				when(0, [el(4, ['onkeydown', 'onfoo', 'onfoocapture'], [el(5, ['onfoo'], [], { as, acts: [act('foo')] })], { as, acts: [act('keydown'), act('foo', false)] })])
			], { as, acts: [act('click'), act('myevent', false)] })
		),
		['set', 0, true], flush, ['set', 0, false], flush, ['set', 0, true], flush
	]);

// ---- after-bindings ----------------------------------------------------------------------------
/** @param {number} key @param {string[]} names @param {number} sig @param {Partial<El>} [more] */
const checkbox = (key, names, sig, more = {}) => el(key, names, [], { binds: [{ types: ['change'], sig }], ...more });
for (const as of /** @type {const} */ ([undefined, 'spread']))
	add(`after-bindings${as ? '-spread' : ''}`, [BINDINGS], `the onchange handler of a checkbox with bind:checked, and the handlers further out, see the state that the binding has written, whatever the order of the attributes and for every change; a handler for the capture phase sees the state before`, () => [
		...start(
			special('window', ['onchange', 'onchangecapture']),
			el(1, ['onchange', 'onchangecapture'], [
				checkbox(2, ['onchange', 'onchangecapture', 'onclick'], 0, { as }),
				when(0, [checkbox(3, ['onchange!'], 1, { as })])
			])
		),
		['fire', 2, 'change', true, true], flush,
		['fire', 3, 'change', true, true], ['fire', 2, 'click', true], ['fire', 3, 'change', true, false],
		['fire', 2, 'change', true, false], flush, ['fire', 2, 'change', true, true], flush, ['fire', 3, 'change', true, true]
	]);

// ---- timing ------------------------------------------------------------------------------------
const DELAYED = ['wheel', 'pointerenter', 'pointercancel', 'touchcancel', 'pointerfoo', 'gotpointercapture', 'scroll'];
const DNAMES = [...DELAYED.map((t) => `on${t}`), 'onpointerdowncapture', 'onpointerdown', 'ontouchstart', 'onclick'];
const DTYPES = [...DELAYED, 'pointerdown', 'touchstart', 'click'];
for (const [name, wait] of /** @type {[string, Step][]} */ ([['flush', flush], ['microtask', micro]]))
	add(`timing-${name}`, [TIMING, POINTER], `the handlers of every kind of type are reached after ${name === 'flush' ? 'a Flush' : 'the microtasks have run'}, for elements and special elements that a mount created and for those that an update created`, () => [
		['host', 100], ['mount', [
			special('window', ['onwheel', 'onpointerdown', 'onping']), el(1, DNAMES),
			when(0, [comp(special('document', ['ontouchstart', 'onping']), el(2, DNAMES))], [comp(special('document', ['onpointerdown']))])
		], 100], wait,
		...fires(1, DTYPES), ...fires('window', ['ping', 'wheel']), ['set', 0, true], wait, ...fires(2, DTYPES), ...fires('document', ['ping', 'touchstart', 'pointerdown']),
		['set', 0, false], wait, ...fires('document', ['ping', 'pointerdown', 'touchstart'])
	]);
add('timing-mounts', [TIMING, POINTER], 'several components are mounted, into elements and into the body: the handlers of all of them are reached after one Flush, and those of the others stay when one is unmounted', () => [
	['host', 100], ['host', 101],
	['mount', [special('body', ['onclick', 'onwheel']), el(1, ['onclick', 'onwheel'])], 'body'],
	['mount', [special('body', ['onclick']), el(2, ['onclick', 'onwheel'])], 100],
	['mount', [special('window', ['onclick', 'onpointerenter']), el(3, ['onclick', 'onpointerenter'])], 101], flush,
	...[1, 2, 3].flatMap((k) => fires(k, ['click', 'wheel', 'pointerenter'])),
	['unmount', 1], ...[1, 3].flatMap((k) => fires(k, ['click', 'wheel', 'pointerenter'])),
	['unmount', 0], ...fires(3, ['click', 'wheel', 'pointerenter'])
]);

// ---- teardown ----------------------------------------------------------------------------------
const MNAMES = ['onplay', 'onplaycapture', 'onpause', 'onwheel', 'onpointerenter', 'onmyevent'];
const MTYPES = ['play', 'pause', 'wheel', 'pointerenter', 'myevent'];
add('teardown-media', [MEDIA], 'events dispatched on a media element that an if block has removed do not reach its handlers, also for an element inside other elements and components; a new element has its own', () => [
	...start(when(0, [el(1, [], [media(2, MNAMES)]), comp(media(3, ['onplay']))], [media(4, ['onplay', 'onwheelcapture'])])),
	...fires(4, ['play', 'wheel']), ['set', 0, true], flush, ...fires(4, ['play', 'wheel']), ...fires(2, MTYPES), ...fires(3, ['play']),
	['set', 0, false], flush, ...fires(2, MTYPES), ...fires(3, ['play']), ...fires(4, ['play', 'wheel'])
]);
add('teardown-unmount', [MEDIA, POINTER], 'after unmount, media elements and the window, the document and the body call no handler, also when unmount comes before the listeners of wheel and pointer types were added', () => [
	['host', 100],
	['mount', [special('window', ['onping', 'onwheel']), special('document', ['onpingcapture', 'onpointerdown']), special('body', ['onping', 'onwheel']), media(1, MNAMES)], 100],
	...fires('body', ['ping']), ['unmount', 0], micro, ...fires('body', ['ping', 'wheel', 'pointerdown']), ...fires(1, MTYPES),
	['mount', [special('window', ['onping', 'onwheel']), comp(special('body', ['onping', 'onwheel'])), media(2, MNAMES)], 100],
	flush, ...fires('body', ['ping', 'wheel']), ...fires(2, ['play', 'wheel']), ['unmount', 0], ...fires('body', ['ping', 'wheel']), ...fires(2, MTYPES), micro, ...fires('body', ['ping', 'wheel']), ...fires(2, MTYPES)
]);
add('teardown-special', [MEDIA], 'the handlers of the special elements of a component that an update removes are not called any more, and those of the components that stay are', () => [
	...start(special('window', ['onping']), when(0, [comp(special('window', ['onping', 'onwheel']), special('body', ['onping']), when(1, [comp(special('document', ['onping', 'onpointerenter']))]))], [comp(special('window', ['onpingcapture', 'onwheel']))])),
	...fires('body', ['ping', 'wheel']), ['set', 0, true], ['set', 1, true], flush, ...fires('body', ['ping', 'wheel', 'pointerenter']),
	['set', 1, false], flush, ...fires('body', ['ping', 'pointerenter']), ['set', 1, true], flush, ['set', 0, false], flush, ...fires('body', ['ping', 'wheel', 'pointerenter'])
]);

// ---- on ----------------------------------------------------------------------------------------
for (const [name, wait] of /** @type {[string, Step][]} */ ([['flush', flush], ['microtask', micro]]))
	add(`on-${name}`, [POINTER], `a listener added with on is called after ${name === 'flush' ? 'a Flush' : 'the microtasks have run'}, and one that is removed before or after that is not, for types whose listeners may be added later and for others`, () => {
		/** @type {Step[]} */
		const adds = [];
		const types = ['wheel', 'pointerdown', 'touchcancel', 'ping'];
		for (const tg of /** @type {Target[]} */ (['window', 1])) for (const t of types) for (const cap of [false, true]) adds.push(['on', tg, t, cap, ++label], ['on', tg, t, cap, ++label]);
		const n = adds.length;
		return [
			...start(el(1, ['onpointerdown', 'onwheel'])), ...adds, ...Array.from({ length: n / 2 }, (_, i) => /** @type {Step} */ (['off', 2 * i])),
			wait, ...fires(1, types), ...Array.from({ length: n / 4 }, (_, i) => /** @type {Step} */ (['off', 4 * i + 1])), ...fires(1, types), wait, ...fires(1, types)
		];
	});
add('on-action', [POINTER, ACTIONS], 'an action adds listeners with on: they are called after the Flush in which the action runs, after those of the event attributes of the element', () => [
	...start(when(0, [el(1, ['onwheel', 'onping'], [], { acts: [['on', 'wheel', false, ++label], act('ping'), ['on', 'ping', false, ++label], ['on', 'pointerenter', true, ++label]] })])),
	['set', 0, true], flush, ...fires(1, ['wheel', 'ping', 'pointerenter'])
]);

// ---- parent-first ------------------------------------------------------------------------------
/** @param {string[]} names @returns {Node[]} */
const specials = (names) => [special('window', names), special('document', names), special('body', names)];
add('parent-first', [PARENT], 'the handlers of svelte:window, svelte:document and svelte:body of a component run before those of the components that it renders, at any depth and in both phases, although its special elements come last in its template', () => {
	const names = ['onping', 'onpingcapture', 'onwheel'];
	return [
		...start(comp(comp(...specials(names)), el(1, [], [comp(...specials(names))]), ...specials(names)), when(0, [], [comp(...specials(names))]), ...specials(names)),
		...fires('body', ['ping', 'wheel'])
	];
});
add('parent-first-later', [PARENT], 'components that updates create add their handlers after those of the components that render them, and after those that exist already', () => {
	const names = ['onping', 'onwheel'];
	const inner = () => comp(when(1, [comp(...specials(names))]), ...specials(names));
	return [
		...start(when(0, [inner()]), inner(), ...specials(names)), ...fires('body', ['ping']),
		['set', 1, true], flush, ...fires('body', ['ping']), ['set', 0, true], flush, ...fires('body', ['ping', 'wheel']),
		['set', 1, false], flush, ['set', 1, true], flush, ...fires('body', ['ping', 'wheel'])
	];
});

// ---- failed mounts -----------------------------------------------------------------------------
const FNAMES = ['onping', 'onpingcapture', 'onwheel'];
for (const [name, body] of /** @type {[string, () => Node[]][]} */ ([
	['child', () => [...specials(FNAMES), media(1, ['onping', 'onwheel']), boom]],
	['later', () => [comp(...specials(FNAMES)), el(1, [], [when(0, [], [comp(...specials(FNAMES), comp(boom))])]), ...specials(FNAMES)]],
	['template', () => [comp(...specials(FNAMES)), ...specials(FNAMES), when(0, [], [['fail']])]]
]))
	add(`failed-mount-${name}`, [FAILED, MEDIA], 'when mount throws, the window, the document and the body keep none of the handlers of the instances created so far, and keep those of a component that is mounted', () => [
		...start(special('window', ['onping', 'onwheel']), special('body', ['onping'])), ['mount', body(), 100],
		...fires('body', ['ping', 'wheel']), micro, ...fires('body', ['ping', 'wheel']), ['mount', body(), 100], flush, ...fires('body', ['ping', 'wheel']), ['unmount', 0], ...fires('body', ['ping', 'wheel'])
	]);
add('failed-hydrate', [FAILED], 'when hydrate throws, the window, the document and the body keep none of the handlers of the instances created so far', () => [
	['host', 100], ['hydrate', [...specials(FNAMES), boom], 100, '<!--[--><!--]-->'], ...fires('body', ['ping']), micro, ...fires('body', ['ping', 'wheel']), flush, ...fires('body', ['ping', 'wheel'])
]);
add('recover', [FAILED, PARENT], 'when hydration fails on a mismatch and the component is rendered on the client, each event attribute of svelte:window, svelte:document and svelte:body has one listener', () => [
	// the element 1 has a child too many in the HTML, which hydration finds after it has attached the handlers
	['host', 100], ['hydrate', [comp(...specials(FNAMES)), ...specials(FNAMES), el(1, ['onclick', 'onwheel'], [el(2, ['onclick']), ['mismatch']])], 100, '<!--[--><!----> <div data-k="1"><div data-k="2"></div><b></b></div><!--]-->'], flush,
	...fires('body', ['ping', 'wheel']), ...fires(1, ['click', 'wheel']), ...fires(2, ['click']), ['unmount', 0], ...fires('body', ['ping', 'wheel'])
], ['hydration_mismatch']);

// ---- random programs ---------------------------------------------------------------------------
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
const POOL = ['ping', 'click', 'wheel', 'pointerdown', 'pointerenter'];
for (let seed = 1; seed <= 12; seed++) {
	const r = rng(seed * 7919);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[Math.floor(r() * xs.length)];
	let key = 0;
	/** @type {number[]} the media elements */
	const kept = [];
	const names = () => [...new Set(Array.from({ length: 1 + Math.floor(r() * 3) }, () => `on${pick(POOL)}${r() < 0.25 ? 'capture' : ''}`))].map((n) => (r() < 0.08 ? `${n}!` : n));
	/** @param {number} depth @param {boolean} top @returns {Node[]} */
	const body = (depth, top) => {
		/** @type {Node[]} */
		const out = [];
		for (let i = 1 + Math.floor(r() * 3); i > 0; i--) {
			const x = r();
			if (depth === 0 || x < 0.2) {
				key++;
				if (r() < 0.4) {
					kept.push(key);
					out.push(media(key, names().filter((n) => !/^on(click|pointerdown)$/.test(n))));
				} else if (r() < 0.3) out.push(checkbox(key, ['onchange'], pick([2, 3])));
				else out.push(el(key, names(), [], { acts: r() < 0.6 ? [act(pick(['ping', 'click'])), act('ping', false)] : [] }));
			} else if (x < 0.4) out.push(el(++key, names(), body(depth - 1, false), { acts: r() < 0.4 ? [act('ping')] : [] }));
			else if (x < 0.7) out.push(comp(...body(depth - 1, true)));
			else out.push(when(pick([0, 1, 2]), body(depth - 1, false), r() < 0.5 ? body(depth - 1, false) : []));
		}
		if (top) for (const o of /** @type {const} */ (['window', 'document', 'body'])) if (r() < 0.45) out.splice(Math.floor(r() * (out.length + 1)), 0, special(o, names()));
		return out;
	};
	add(`random-${seed}`, [ACTIONS, BINDINGS, TIMING, MEDIA, POINTER, PARENT, FAILED], `random components (seed ${seed})`, () => {
		/** @type {Step[]} */
		const steps = [['host', 100], ['host', 101]];
		const first = key;
		steps.push(['mount', body(3, true), 100], flush);
		const second = body(2, true);
		steps.push(['mount', r() < 0.5 ? [...second, boom] : second, 101], pick([flush, micro]));
		const all = Array.from({ length: key - first }, (_, i) => first + 1 + i);
		// ['any', keys, type, property]: a dispatch on the first of the elements that is in the document
		for (let i = 0; i < 7; i++) {
			steps.push(['set', pick([0, 1, 2]), r() < 0.6], pick([flush, micro]));
			for (const t of [pick(POOL), 'ping']) steps.push(/** @type {any} */ (['any', all.filter(() => r() < 0.5), t]));
			if (r() < 0.5) steps.push(/** @type {any} */ (['any', all.filter(() => r() < 0.7), 'change', r() < 0.5]));
			if (kept.length) steps.push(/** @type {any} */ (['media', pick(kept), pick(['ping', 'wheel', 'pointerenter'])]));
			steps.push(...fires('body', [pick(POOL)]));
		}
		return steps;
	});
}

// ---- the model ---------------------------------------------------------------------------------
/** @param {any} input */
const model = (input) => JSON.parse(execFileSync(BIN, ['event-timing'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** The keys of the elements of a fragment for the values `v` of the variables. @param {Node[]} nodes @param {boolean[]} v @returns {{ key: number, input: boolean }[]} */
const live = (nodes, v) => nodes.flatMap((n) =>
	n[0] === 'el' ? [{ key: n[1].key, input: n[1].binds.length > 0 }, ...live(n[2], v)]
	: n[0] === 'comp' ? live(n[2], v)
	: n[0] === 'if' ? live(v[n[1]] ? n[2] : n[3], v) : []);
/** @param {Node[]} nodes @returns {boolean} */
const throws = (nodes) => nodes.some((n) => (n[0] === 'comp' ? n[1] || throws(n[2]) : false));

/**
 * Replaces the steps `any` and `media` of a random program by dispatches on elements that are in the
 * document, or that were (media elements only). A dispatch that writes a variable is followed by a Flush.
 * @param {Step[]} steps @returns {Step[]}
 */
function resolve(steps) {
	/** @type {Step[]} */
	const out = [];
	const vals = [false, false, false, false];
	/** @type {Node[][]} */
	const mounted = [];
	const seen = new Set();
	/** @type {Map<number, number>} */
	const sig = new Map();
	/** @param {Node[]} ns */
	const scan = (ns) => ns.forEach((n) => {
		if (n[0] === 'el') { if (n[1].binds.length) sig.set(n[1].key, n[1].binds[0].sig); scan(n[2]); }
		else if (n[0] === 'comp') scan(n[2]);
		else if (n[0] === 'if') { scan(n[2]); scan(n[3]); }
	});
	for (const s of /** @type {any[]} */ (steps)) {
		if (s[0] === 'mount' && !throws(s[1])) { mounted.push(s[1]); scan(s[1]); }
		if (s[0] === 'set') vals[s[1]] = s[2];
		const now = mounted.flatMap((m) => live(m, vals));
		if (s[0] === 'any') {
			const e = now.find((x) => s[1].includes(x.key) && x.input === (s[2] === 'change'));
			if (!e) continue;
			if (s[2] === 'change') {
				out.push(['fire', e.key, 'change', true, s[3]], flush);
				vals[/** @type {number} */ (sig.get(e.key))] = s[3];
			} else out.push(['fire', e.key, s[2], true]);
		} else if (s[0] === 'media') {
			if (seen.has(s[1])) out.push(['fire', s[1], s[2], true]);
		} else out.push(s);
		if (s[0] === 'flush' || s[0] === 'microtask' || s[0] === 'any') for (const e of mounted.flatMap((m) => live(m, vals))) seen.add(e.key);
	}
	return out;
}

/** The lines that a test expects: one for each dispatch. @param {Case} c @param {Step[]} steps */
function expected(c, steps) {
	const [a, b] = [true, false].map((delay) => model({ delay, steps }));
	if (JSON.stringify(a) !== JSON.stringify(b)) throw new Error(`${c.name}: the expected calls depend on the delay\n${JSON.stringify(a)}\n${JSON.stringify(b)}`);
	if (a.broken || !a.finished) throw new Error(`${c.name}: an update throws or does not end`);
	const vars = JSON.stringify(steps).includes('"binds":[{') ? 4 : 0;
	return {
		errors: a.errors,
		lines: a.fires.map((/** @type {any} */ f) => `${f.by ? 'action: ' : ''}${f.type}:${f.seen.map((/** @type {any} */ [lab, v]) => ` ${lab}${vars ? `/${v.map(Number).join('')}` : ''}`).join('')}`),
		vars
	};
}

// ---- the Svelte program ------------------------------------------------------------------------
/** @param {any} x */
const q = (x) => (typeof x === 'string' && !/['\\\n]/.test(x) ? `'${x}'` : JSON.stringify(x));

/** The files of the components of a case, and the name of the component of each mounted fragment. @param {Case} c */
function components(c) {
	/** @type {Record<string, string>} */
	const files = {};
	let n = 0;
	/** @param {Attr} a */
	const handler = (a) => `h(${a.lab}${a.stop ? ", 'stop'" : ''})`;
	/** @param {Node[]} nodes @param {boolean} err @returns {string} */
	const write = (nodes, err) => {
		const name = `C${++n}`;
		/** @type {string[]} */
		const used = [];
		const imports = new Set(['h']);
		/** @param {Node[]} ns @param {string} indent @returns {string} */
		const markup = (ns, indent) => ns.map((x) => {
			switch (x[0]) {
				case 'el': {
					const e = x[1];
					const tag = e.media ? (e.key % 2 ? 'video' : 'audio') : e.binds.length ? 'input' : 'div';
					const as = e.attrs.map((a) => (e.as ? `${a.name}: ${handler(a)}` : `${a.name}={${handler(a)}}`));
					const items = [`data-k="${e.key}"`];
					if (e.binds.length) items.push('type="checkbox"');
					if (e.as) items.push(`{...{ ${as.join(', ')} }}`);
					else items.push(...as);
					// the binding after the event attributes in source order, which does not matter
					for (const b of e.binds) { imports.add('s'); items.push(`bind:checked={s.v[${b.sig}]}`); }
					e.acts.forEach((a, i) => {
						const f = a[0] === 'fire' ? `fires(${q(a[1])}, ${a[2]})` : `adds(${a.slice(1).map((y) => q(y)).join(', ')})`;
						imports.add(a[0] === 'fire' ? 'fires' : 'adds');
						if (i % 2) items.push(`{@attach ${f}}`);
						else { imports.add('run'); items.push(`use:run={${f}}`); }
					});
					const open = `${indent}<${tag} ${items.join(' ')}`;
					if (tag === 'input') return `${open} />\n`;
					return x[2].length ? `${open}>\n${markup(x[2], indent + '\t')}${indent}</${tag}>\n` : `${open}></${tag}>\n`;
				}
				case 'special': return `${indent}<svelte:${x[1]} ${x[2].map((a) => `${a.name}={${handler(a)}}`).join(' ')} />\n`;
				case 'comp': {
					const child = write(x[2], x[1]);
					used.push(child);
					return `${indent}<${child} />\n`;
				}
				case 'if': imports.add('s'); return `${indent}{#if s.v[${x[1]}]}\n${markup(x[2], indent + '\t')}${x[3].length ? `${indent}{:else}\n${markup(x[3], indent + '\t')}` : ''}${indent}{/if}\n`;
				case 'fail': imports.add('boom'); return `${indent}<p>{boom()}</p>\n`;
				case 'mismatch': return '';
			}
		}).join('');
		const m = markup(nodes, '');
		if (err) imports.add('boom');
		const used_ = [...imports].filter((i) => new RegExp(`\\b${i}\\b`).test(m) || (err && i === 'boom')).sort();
		const script = [
			...(used_.length ? [`\timport { ${used_.join(', ')} } from './page.svelte.js';`] : []),
			...used.map((u) => `\timport ${u} from './${u}.svelte';`), ...(err ? ['', '\tboom();'] : [])
		];
		files[`${name}.svelte`] = `<script>\n${script.join('\n')}\n</script>\n${m ? `\n${m}` : ''}`;
		return name;
	};
	const roots = c.steps.map((s) => (s[0] === 'mount' || s[0] === 'hydrate' ? write(s[1], false) : ''));
	return { files, roots };
}

const PAGE = `// Generated by tools/lean-packages/12-events-05.js. Do not edit: regenerate.
import { hydrate, mount, unmount } from 'svelte';
import { on } from 'svelte/events';

/** The state variables, and the dispatches so far. */
export const s = $state({ v: [false, false, false, false] });
let lines = [];
let current = null;
let errors = 0;
let withState = false;
let mounted = [];
let listeners = [];
let nodes = new Map();

/** A handler that records its number and the state that it sees. */
export const h = (label, effect) => (event) => {
	current.push(withState ? \`\${label}/\${s.v.map(Number).join('')}\` : label);
	if (effect === 'stop') event.stopPropagation();
};

function dispatch(node, type, bubbles, prefix) {
	const outer = current;
	current = [];
	node.dispatchEvent(new Event(type, { bubbles, cancelable: true }));
	lines.push([\`\${prefix}\${type}:\`, ...current].join(' '));
	current = outer;
}

/** Actions and attachments. */
export const run = (node, f) => f(node);
export const fires = (type, bubbles) => (node) => dispatch(node, type, bubbles, 'action: ');
export const adds = (type, capture, label) => (node) => {
	listeners.push(on(node, type, h(label), { capture }));
};

export function boom() {
	throw new Error('boom');
}

/** The elements by key; one that was removed is kept. */
function scan() {
	for (const node of document.querySelectorAll('[data-k]')) nodes.set(node.dataset.k, node);
}
const node = (target) => ({ window, document, body: document.body })[target] ?? nodes.get(String(target));

function create(f) {
	try {
		mounted.push(f());
	} catch (error) {
		if (error.message !== 'boom') throw error;
		errors++;
	}
	scan();
}

/** The operations of the test. */
export const page = {
	/** Waits for the microtasks only: no task runs before the test goes on, so a listener that a timer adds is too late. */
	async microtasks() {
		for (let i = 0; i < 100; i++) await null;
	},
	reset(state) {
		s.v = [false, false, false, false];
		[lines, current, errors, withState, mounted, listeners, nodes] = [[], null, 0, state, [], [], new Map()];
	},
	host(key) {
		const div = document.createElement('div');
		div.dataset.k = key;
		document.body.append(div);
		scan();
	},
	mount: (component, target) => create(() => mount(component, { target: node(target) })),
	hydrate: (component, target, html) => create(() => {
		node(target).innerHTML = html;
		return hydrate(component, { target: node(target) });
	}),
	unmount(i) {
		unmount(mounted.splice(i, 1)[0]);
	},
	set(i, value) {
		s.v[i] = value;
	},
	scan,
	/** Dispatches an event; \`checked\`: the user has changed the checkbox before. */
	fire(target, type, bubbles = true, checked) {
		if (checked !== undefined) node(target).checked = checked;
		dispatch(node(target), type, bubbles, '');
	},
	on(target, type, capture, label) {
		listeners.push(on(node(target), type, h(label), { capture }));
	},
	off(i) {
		listeners[i]();
	},
	get errors() {
		return errors;
	},
	/** The dispatches since the last call. */
	take() {
		return lines.splice(0);
	},
	end() {
		for (const off of listeners) off();
		while (mounted.length) this.unmount(0);
	}
};
`;

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	c.steps = resolve(c.steps);
	const { errors, lines, vars } = expected(c, c.steps);
	const { files: made, roots } = components(c);
	for (const [name, text] of Object.entries(made)) files.set(`${c.name}/${name}`, text);
	files.set(`${c.name}/page.svelte.js`, PAGE);
	const names = roots.filter(Boolean);
	files.set(`${c.name}/main.svelte`, `<script module>\n\timport { page } from './page.svelte.js';\n${names.map((n) => `\timport ${n} from './${n}.svelte';\n`).join('')}</script>\n\n<script>\n\texport const get = () => ({ page${names.map((n) => `, ${n}`).join('')} });\n</script>\n`);
	/** @type {string[]} */
	const out = [];
	let wait = false;
	// one assertion for the dispatches between two other steps
	let at = 0;
	c.steps.forEach((s, i) => {
		const isFire = s[0] === 'fire';
		if (s[0] === 'fire') out.push(`page.fire(${s.slice(1).filter((x, k) => !(k === 2 && x === true && s[4] === undefined)).map((x) => q(x)).join(', ')});`);
		else if (s[0] === 'mount') out.push(`page.mount(${roots[i]}, ${q(s[2])});`);
		else if (s[0] === 'hydrate') out.push(`page.hydrate(${roots[i]}, ${q(s[2])}, ${q(s[3])});`);
		else if (s[0] === 'flush') out.push('flushSync();', 'page.scan();');
		else if (s[0] === 'microtask') { wait = true; out.push('await page.microtasks();', 'page.scan();'); }
		else out.push(`page.${s[0]}(${s.slice(1).map((x) => q(x)).join(', ')});`);
		const next = c.steps[i + 1];
		const mayAct = s[0] === 'flush' || s[0] === 'microtask';
		if ((isFire && next?.[0] !== 'fire') || mayAct) {
			const end = model({ delay: false, steps: c.steps.slice(0, i + 1) }).fires.length;
			if (end > at) out.push(`assert.deepEqual(page.take(), [${lines.slice(at, end).map((/** @type {string} */ l) => `'${l}'`).join(', ')}]);`);
			at = end;
		}
	});
	if (at !== lines.length) throw new Error(`${c.name}: dispatches without an assertion`);
	if (errors || c.steps.some((s) => s[0] === 'hydrate')) out.push(`assert.equal(page.errors, ${errors}, 'the calls of mount and hydrate that threw');`);
	files.set(`${c.name}/test.js`, `// Generated by tools/lean-packages/12-events-05.js from the Lean model of the listeners of a page
// (formal/lean/SvelteRender/Pkg12Events05*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

// Each line is a dispatch: the type and the numbers of the handlers called${vars ? ', with the state variables that they see' : ''}.
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${q(`${c.what} (generated from the Lean model; client only: the test mounts the components itself)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: true },${c.warnings ? `\n\truntimeWarnings: ${JSON.stringify(c.warnings)},` : ''}

	${wait ? 'async ' : ''}test({ assert, flushSync, instance }) {
		const { page${names.map((n) => `, ${n}`).join('')} } = instance.get();
		page.reset(${vars > 0});
		try {
${out.map((l) => `\t\t\t${l}\n`).join('')}		} finally {
			page.end();
		}
	}
});
`);
}

// ---- output ------------------------------------------------------------------------------------
/** @param {string} dir @returns {string[]} */
const walk = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(path.join(dir, e.name)) : [path.relative(OUT, path.join(dir, e.name))])) : []);
const present = walk(OUT);
/** @type {string[]} */
const problems = [];
for (const [name, text] of files) {
	const file = path.join(OUT, name);
	const old = fs.existsSync(file) ? fs.readFileSync(file, 'utf8') : null;
	if (old === text) continue;
	if (check) problems.push(`${old === null ? 'missing' : 'different'}: ${KEY}/${name}`);
	else {
		fs.mkdirSync(path.dirname(file), { recursive: true });
		fs.writeFileSync(file, text);
	}
}
for (const name of present) {
	if (files.has(name)) continue;
	if (check) problems.push(`extra: ${KEY}/${name}`);
	else {
		fs.unlinkSync(path.join(OUT, name));
		const dir = path.dirname(path.join(OUT, name));
		if (fs.readdirSync(dir).length === 0) fs.rmdirSync(dir);
	}
}
if (problems.length) {
	console.error(`${problems.join('\n')}\nrun: node tools/lean-packages/12-events-05.js`);
	process.exit(1);
}
console.log(`${KEY}: ${cases.length} tests${check ? ' are up to date' : ''}`);
