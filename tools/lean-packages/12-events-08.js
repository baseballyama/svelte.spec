#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-12-events-08) for event.attach.teardown-media: the
 * managed listeners of media elements and special elements over updates and destruction, from the Lean model
 * (formal/lean/SvelteRender/Pkg12Events08*.lean, `svelte-model event-teardown`):
 *
 * - later-updates: updates add, exchange and remove the handlers of media elements with spread attributes and
 *   of `svelte:element`;
 * - blocks, special, own-handler, unmount: if blocks, key blocks, each blocks, components, a handler that
 *   removes its own element, `unmount` and a failed `mount` destroy media elements and special elements;
 * - tag-change: a `svelte:element` whose tag changes;
 * - defect-spread-teardown, defect-dynamic-teardown: media elements with spread attributes and media elements
 *   that `svelte:element` created are destroyed; an event dispatched on them afterwards calls no handler;
 * - random-*: random components and updates.
 *
 * svelte 5.59.2 keeps the listeners of a destroyed media element that has spread attributes or was created by
 * `svelte:element` (sec-annex-f-teardown-media-spread, test 12-events/teardown-media-spread, an expected
 * failure). The tests `defect-*` are expected failures for the same reason. The other tests dispatch events on
 * such an element only while it is live, so they do not fail. For elements that are not media elements the behavior after their removal is
 * implementation-defined, and nothing is dispatched on them then. The generator checks both.
 *
 * An implementation may delay the listeners of some types. The generator runs the model with and without the
 * delay and fails if the expected calls differ.
 *
 *   node tools/lean-packages/12-events-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-12-events-08';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const TEARDOWN = 'event.attach.teardown-media';
const UPDATE = 'event.spread.update';

// ---- programs ----------------------------------------------------------------------------------
/**
 * @typedef {[number | null, boolean]} Cond a state variable and the value that it must have
 * @typedef {{ name: string, lab: number, stop?: boolean, sets?: [number, boolean][], when?: Cond }} Attr
 * A part of a merged object: a spread attribute, or with `one` an attribute written on the element.
 * @typedef {{ if?: Cond, attrs: Attr[], one?: boolean }} Piece
 * @typedef {{ key: number, tag: string, attrs?: Attr[], merged?: Piece[] }} El
 * @typedef {['el', El, Node[]]
 *   | ['dynamic', El, number, string | null, string | null]
 *   | ['special', string, Attr[]]
 *   | ['comp', boolean, Node[]]
 *   | ['if', number, Node[], Node[]]
 *   | ['key', number, Node[]]
 *   | ['each', [number | null, boolean, string][], Record<string, Node[]>]} Node
 * `dynamic`: a svelte:element with the first tag when the variable is true, and the second when it is false.
 * @typedef {string | number} Target
 * @typedef {['host', number] | ['mount', Node[], Target] | ['unmount', number] | ['set', number, boolean] | ['flush'] | ['fire', Target, string, boolean]} Step
 * @typedef {{ name: string, spec: string[], what: string, steps: Step[], defect?: boolean }} Case
 * `defect`: the case dispatches events on destroyed elements with merged objects, which must all be media elements.
 */
let label = 0;
/** An event attribute with a new label. @param {string} name @param {Partial<Attr>} [more] @returns {Attr} */
const at = (name, more = {}) => ({ name, lab: ++label, ...more });
/** @param {number} key @param {string} tag @param {string[]} names @returns {Node} */
const plain = (key, tag, names) => ['el', { key, tag, attrs: names.map((n) => at(n)) }, []];
/** @param {number} key @param {string} tag @param {Piece[]} merged @returns {Node} */
const spread = (key, tag, merged) => ['el', { key, tag, merged }, []];
/** @param {Node[]} kids @returns {Node} */
const div = (...kids) => ['el', { key: 0, tag: 'div', attrs: [] }, kids];
/** @param {Node[]} body @returns {Node} */
const comp = (...body) => ['comp', false, body];
/** @param {string} o @param {string[]} names @returns {Node} */
const special = (o, names) => ['special', o, names.map((n) => at(n))];
/** @type {Step} */
const flush = ['flush'];
/** Events that do not bubble: only the handlers of the target, and capture handlers further out, are called. @param {Target} tg @param {string[]} types @returns {Step[]} */
const fires = (tg, ...types) => types.map((t) => ['fire', tg, t, false]);
/** @param {number} s @param {boolean} v @returns {Step[]} */
const set = (s, v) => [['set', s, v], flush];
/** @param {Node[]} body @returns {Step[]} */
const start = (...body) => [['host', 100], ['mount', body, 100], flush];

/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} what @param {() => Step[]} steps @param {boolean} [defect] */
function add(name, spec, what, steps, defect = false) {
	label = 0;
	cases.push({ name, spec, what, steps: steps(), defect });
}

const TYPES = ['play', 'wheel', 'ping'];
add('later-updates', [UPDATE], 'updates add, exchange and remove the handlers of media elements with spread attributes and of svelte:element; an event calls the present handler once, and none when there is none', () => {
	/** `play`: null, then a function; `wheel` in both phases: the key appears; `ping`: one function, then another. @param {boolean} one @returns {Piece[]} */
	const merged = (one) => [
		{ one, attrs: [at('onplay', { when: [0, true] })] },
		...(one ? [] : [{ if: /** @type {Cond} */ ([1, true]), attrs: [at('onwheel'), at('onwheelcapture')] }]),
		{ one, attrs: [at('onping')] },
		...(one ? [] : [{ if: /** @type {Cond} */ ([1, true]), attrs: [at('onping')] }])
	];
	const all = [1, 2, 3].flatMap((k) => fires(k, ...TYPES));
	return [
		...start(spread(1, 'video', merged(false)), spread(2, 'audio', [...merged(true), ...merged(false)]), ['dynamic', { key: 3, tag: '', merged: merged(true) }, 2, null, 'video']),
		...all, ...set(0, true), ...all, ...set(1, true), ...all, ...set(0, false), ...all, ...set(1, false), ...set(0, true), ...all
	];
});
add('blocks', [TEARDOWN], 'events dispatched on a media element that an if or each block, alone or nested, has removed do not reach its handlers; the elements that stay, and the new one of a key block, have theirs', () => {
	const names = ['onplay', 'onplaycapture', 'onwheel', 'onping'];
	const keys = [1, 2, 3, 4, 5];
	const all = keys.flatMap((k) => fires(k, ...TYPES));
	return [
		['set', 0, true],
		...start(
			['if', 0, [plain(1, 'video', names)], []],
			['key', 1, [plain(2, 'audio', names)]],
			['each', [[0, true, 'a'], [null, true, 'b'], [0, false, 'a']], { a: [comp(plain(3, 'video', names))], b: [div(plain(4, 'video', names))] }],
			['each', [[2, false, 'c']], { c: [['if', 0, [], [div(plain(5, 'audio', names))]]] }]
		),
		...all.filter((s) => s[1] !== 5),
		...set(0, false), ...all,
		// the key block: the element 2 is another one now
		...set(1, true), ...fires(2, ...TYPES), ...set(2, true), ...all, ...set(0, true), ...all
	];
});
add('special', [TEARDOWN], 'the handlers of svelte:window, svelte:document and svelte:body of the components that each, if and key blocks remove are not called any more, and the others are', () => {
	const names = ['onping', 'onpingcapture', 'onwheel'];
	const all = ['window', 'document', 'body'].flatMap((o) => fires(o, 'ping', 'wheel'));
	return [
		...start(
			special('window', ['onping']),
			['each', [[0, true, 'a'], [null, true, 'b'], [1, true, 'c']], { a: [comp(special('window', names), special('body', names))], b: [comp(special('document', names))], c: [comp(['if', 0, [comp(special('body', names))], []])] }]
		),
		...all, ...set(0, true), ...all, ...set(1, true), ...all, ...set(0, false), ...all, ...set(1, false), ...all
	];
});
add('own-handler', [TEARDOWN], 'a handler that writes the state on which its own media element or component depends is called once: after the Flush it is gone', () => [
	['set', 0, true], ['set', 1, true],
	...start(
		['if', 0, [['el', { key: 1, tag: 'video', attrs: [at('onplay', { sets: [[0, false]] })] }, []]], []],
		['if', 1, [comp(['special', 'window', [at('onping', { sets: [[1, false]] })]])], []]
	),
	...fires(1, 'play'), flush, ...fires(1, 'play'), ...fires('window', 'ping'), flush, ...fires('window', 'ping')
]);
add('tag-change', ['svelte-element.tag-change', 'svelte-element.attributes', UPDATE], 'a svelte:element whose tag changes between media elements and others has the handlers of its attributes on the new element, also those that updates add', () => {
	/** @returns {Piece[]} */
	const merged = () => [{ one: true, attrs: [at('onplay', { when: [1, true] })] }, { one: true, attrs: [at('onping')] }, { attrs: [at('onwheel')] }];
	const all = [1, 2].flatMap((k) => fires(k, ...TYPES));
	return [
		...start(['dynamic', { key: 1, tag: '', merged: merged() }, 0, 'video', 'audio'], ['dynamic', { key: 2, tag: '', merged: merged() }, 0, 'div', 'video']),
		...all, ...set(0, true), ...all, ...set(1, true), ...all, ...set(0, false), ...all
	];
});
add('unmount', [TEARDOWN], 'after unmount, and after a mount that throws, media elements, the window, the document and the body call no handler, also when their listeners had not been added yet; another component keeps its handlers', () => {
	const names = ['onplay', 'onwheel', 'onping'];
	/** @param {number} key @returns {Node[]} */
	const body = (key) => [special('window', names), comp(special('document', names), special('body', names)), plain(key, 'video', names)];
	const objects = ['window', 'document', 'body'].flatMap((o) => fires(o, 'ping', 'wheel'));
	return [
		...start(...body(1)), ['host', 101], ['mount', body(2), 101], ['unmount', 1], ...fires(2, ...TYPES), ...objects, flush, ...fires(2, ...TYPES), ...objects,
		['mount', [...body(3), ['comp', true, []]], 101], ...objects, flush, ...objects, ...fires(1, ...TYPES),
		['unmount', 0], ...fires(1, ...TYPES), ...objects
	];
});

/** A merged object with a handler for `play` from the creation on, one for `wheel` and one for `ping` that an update of the variable 1 adds: a value that was null, and a key that was missing. @returns {Piece[]} */
const late = () => [{ attrs: [at('onplay'), at('onwheel', { when: [1, true] })] }, { if: [1, true], attrs: [at('onping'), at('onpingcapture')] }];
add('defect-spread-teardown', [TEARDOWN], 'an event dispatched on a media element with spread attributes after an if, key or each block, or unmount, has destroyed it calls no handler: neither one that it had when it was created nor one that a later update added', () => {
	const all = [1, 2, 3].flatMap((k) => fires(k, ...TYPES));
	return [
		['set', 0, true],
		...start(
			['if', 0, [spread(1, 'video', late())], []],
			['each', [[0, true, 'a']], { a: [comp(div(spread(2, 'audio', late())))] }],
			spread(3, 'video', late())
		),
		...all, ...set(1, true), ...all, ...set(0, false), ...all, ['unmount', 0], ...all
	];
}, true);
add('defect-dynamic-teardown', [TEARDOWN], 'an event dispatched on a media element that svelte:element created calls no handler after its tag has become null, an if block has removed it, or unmount has destroyed it: neither one that it had when it was created nor one that a later update added', () => {
	const all = [1, 2, 3].flatMap((k) => fires(k, ...TYPES));
	return [
		['set', 0, true],
		...start(
			['dynamic', { key: 1, tag: '', merged: late() }, 0, 'video', null],
			['if', 0, [['dynamic', { key: 2, tag: '', merged: late() }, 2, 'video', 'audio']], []],
			['dynamic', { key: 3, tag: '', merged: late() }, 2, 'video', 'audio']
		),
		...all, ...set(1, true), ...all, ...set(0, false), ...all, ['unmount', 0], ...all
	];
}, true);

/** The number of random programs that become tests: the first ones with enough dispatches on destroyed elements. */
const RANDOM = 6;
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
for (let seed = 1; seed <= 40; seed++) {
	const r = rng(seed * 104729);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[Math.floor(r() * xs.length)];
	let key = 0;
	/** @returns {string[]} */
	const names = () => [...new Set(Array.from({ length: 1 + Math.floor(r() * 3) }, () => `on${pick(TYPES)}${r() < 0.25 ? 'capture' : ''}`))];
	/** @returns {Cond} */
	const cond = () => [pick([0, 1, 2]), r() < 0.5];
	/** @returns {Piece[]} */
	const merged = () => Array.from({ length: 1 + Math.floor(r() * 3) }, () => ({ ...(r() < 0.5 ? { if: cond() } : {}), attrs: names().map((n) => at(n, r() < 0.6 ? { when: cond() } : {})) }));
	/** @param {number} depth @param {boolean} top @returns {Node[]} */
	const body = (depth, top) => {
		/** @type {Node[]} */
		const out = [];
		for (let i = 1 + Math.floor(r() * 3); i > 0; i--) {
			const x = r();
			if (depth === 0 || x < 0.35) {
				const y = r();
				const tag = pick(['video', 'audio']);
				if (y < 0.4) out.push(plain(++key, tag, names()));
				else if (y < 0.75) out.push(spread(++key, tag, merged()));
				else out.push(['dynamic', { key: ++key, tag: '', merged: merged() }, pick([0, 1, 2]), tag, pick(['video', 'div', null])]);
			} else if (x < 0.5) out.push(comp(...body(depth - 1, true)));
			else if (x < 0.7) out.push(['if', pick([0, 1, 2]), body(depth - 1, false), r() < 0.5 ? body(depth - 1, false) : []]);
			else if (x < 0.8) out.push(['key', pick([0, 1, 2]), body(depth - 1, false)]);
			else out.push(['each', [[...cond(), 'a'], [...cond(), 'b']], { a: body(depth - 1, false), b: body(depth - 1, false) }]);
		}
		if (top) for (const o of ['window', 'document', 'body']) if (r() < 0.4) out.push(special(o, names()));
		return out;
	};
	add(`random-${seed}`, [TEARDOWN, UPDATE], `random components and updates (seed ${seed})`, () => {
		const steps = start(...body(3, true));
		for (let i = 0; i < 8; i++) {
			steps.push(...set(pick([0, 1, 2]), r() < 0.5));
			// ['any', type]: a dispatch on each element on which it is allowed (`resolve`)
			steps.push(/** @type {any} */ (['any', pick(TYPES)]), ...fires('body', pick(TYPES)));
		}
		return steps;
	});
}

// ---- the elements on which an event may be dispatched --------------------------------------------
/** Whether the tag, or null, is that of a media element. @param {string | null} t */
const media = (t) => t === null || /^(video|audio)$/.test(t);
/** The elements of a fragment: whether each is live for the values `v`, and whether it may be used after its removal (`defect`: also with a merged object). @param {boolean} defect @param {Node[]} nodes @param {boolean[]} v @param {boolean} on @returns {{ key: number, live: boolean, after: boolean }[]} */
const elements = (defect, nodes, v, on) => nodes.flatMap((n) => {
	switch (n[0]) {
		case 'el': return [...(n[1].key ? [{ key: n[1].key, live: on, after: (defect || !n[1].merged) && media(n[1].tag) }] : []), ...elements(defect, n[2], v, on)];
		case 'dynamic': return [{ key: n[1].key, live: on && n[v[n[2]] ? 3 : 4] !== null, after: defect && media(n[3]) && media(n[4]) }];
		case 'special': return [];
		case 'comp': return elements(defect, n[2], v, on);
		case 'if': return [...elements(defect, n[2], v, on && v[n[1]]), ...elements(defect, n[3], v, on && !v[n[1]])];
		case 'key': return elements(defect, n[2], v, on);
		case 'each': return Object.entries(n[2]).flatMap(([k, b]) => elements(defect, b, v, on && n[1].some(([s, x, k2]) => k2 === k && (s === null || v[s] === x))));
	}
});
/** @param {Node[]} nodes @returns {boolean} */
const throws = (nodes) => nodes.some((n) => n[0] === 'comp' && (n[1] || throws(n[2])));

/** Expands the steps `any` of a random program, and checks that no other step is a dispatch on an element for which the reference or the specification leaves the result open. @param {Case} c */
function resolve(c) {
	const v = [false, false, false];
	/** @type {{ nodes: Node[], on: boolean }[]} */
	const mounted = [];
	const seen = new Set();
	/** The number of dispatches on elements that were destroyed. */
	let dead = 0;
	/** @type {Step[]} */
	const out = [];
	for (const s of /** @type {any[]} */ (c.steps)) {
		const els = mounted.flatMap((m) => elements(c.defect === true, m.nodes, v, m.on));
		for (const e of els) if (e.live) seen.add(e.key);
		const allowed = els.filter((e) => e.live || (e.after && seen.has(e.key)));
		if (s[0] === 'any') {
			for (const e of allowed) out.push(['fire', e.key, s[1], false]);
			dead += allowed.filter((e) => !e.live).length;
			continue;
		}
		out.push(s);
		if (s[0] === 'mount' && !throws(s[1])) mounted.push({ nodes: s[1], on: true });
		if (s[0] === 'unmount') mounted.filter((m) => m.on)[s[1]].on = false;
		if (s[0] === 'set') v[s[1]] = s[2];
		if (s[0] === 'fire' && typeof s[1] === 'number' && !allowed.some((e) => e.key === s[1])) {
			// own-handler: the handlers write the state, which is not followed here, on a plain media element
			throw new Error(`${c.name}: a dispatch on the element ${s[1]}, which is not live`);
		}
	}
	return { steps: out, dead };
}

// ---- the model ---------------------------------------------------------------------------------
/** A fragment in the form of `svelte-model event-teardown`; the special elements of a component come first. @param {Node[]} nodes @returns {any[]} */
const forModel = (nodes) => [...nodes.filter((n) => n[0] === 'special'), ...nodes.filter((n) => n[0] !== 'special')].map((n) => {
	switch (n[0]) {
		case 'el': return ['el', n[1], forModel(n[2])];
		case 'dynamic': {
			const tags = /** @type {string[]} */ ([n[3], n[4]].filter((t) => t !== null));
			return ['blk', [[n[2], true, n[3]], [n[2], false, n[4]]].filter((k) => k[2] !== null), Object.fromEntries(tags.map((tag) => [tag, [['el', { ...n[1], tag }, []]]]))];
		}
		case 'special': return n;
		case 'comp': return ['comp', n[1], forModel(n[2])];
		case 'if': return ['blk', [[n[1], true, 'then'], [n[1], false, 'else']], { then: forModel(n[2]), else: forModel(n[3]) }];
		case 'key': return ['blk', [[n[1], true, 'true'], [n[1], false, 'false']], { true: forModel(n[2]), false: forModel(n[2]) }];
		case 'each': return ['blk', n[1], Object.fromEntries(Object.entries(n[2]).map(([k, b]) => [k, forModel(b)]))];
	}
});
/** @param {Step[]} steps */
function run(steps) {
	const input = steps.map((s) => (s[0] === 'mount' ? ['mount', forModel(s[1]), s[2]] : s));
	const [a, b] = [true, false].map((delay) => JSON.parse(execFileSync(BIN, ['event-teardown'], { input: JSON.stringify({ delay, steps: input }), encoding: 'utf8', maxBuffer: 1 << 28 })));
	if (a.error) throw new Error(a.error);
	return { a, b };
}

// ---- the Svelte program ------------------------------------------------------------------------
/** @param {Cond} c */
const test = ([s, b]) => (s === null ? 'true' : `${b ? '' : '!'}s.v[${s}]`);
/** @param {Attr} a */
const handler = (a) => {
	const f = `h(${a.lab}${a.sets ? `, ${JSON.stringify(a.sets)}` : ''})`;
	return a.when ? `${test(a.when)} ? ${f} : null` : f;
};

/** The files of the components of a case, and the name of the component of each mounted fragment. @param {Case} c */
function components(c) {
	/** @type {Record<string, string>} */
	const files = {};
	let n = 0;
	/** @param {Node[]} nodes @param {boolean} err @returns {string} */
	const write = (nodes, err) => {
		const name = `C${++n}`;
		/** @type {string[]} */
		const used = [];
		/** @param {El} e */
		const attributes = (e) => [
			...(e.key ? [`data-k="${e.key}"`] : []),
			...(e.attrs ?? []).map((a) => `${a.name}={${handler(a)}}`),
			...(e.merged ?? []).flatMap((p) => {
				if (p.one) return p.attrs.map((a) => `${a.name}={${handler(a)}}`);
				const o = `{ ${p.attrs.map((a) => `${a.name}: ${handler(a)}`).join(', ')} }`;
				return [p.if ? `{...${test(p.if)} ? ${o} : {}}` : `{...${o}}`];
			})
		].map((x) => ` ${x}`).join('');
		/** @param {Node[]} ns @param {string} i @returns {string} */
		const markup = (ns, i) => ns.map((x) => {
			switch (x[0]) {
				case 'el': return x[2].length ? `${i}<${x[1].tag}${attributes(x[1])}>\n${markup(x[2], i + '\t')}${i}</${x[1].tag}>\n` : `${i}<${x[1].tag}${attributes(x[1])}></${x[1].tag}>\n`;
				case 'dynamic': return `${i}<svelte:element this={s.v[${x[2]}] ? ${q(x[3])} : ${q(x[4])}}${attributes(x[1])}></svelte:element>\n`;
				case 'special': return `${i}<svelte:${x[1]}${attributes({ key: 0, tag: '', attrs: x[2] })} />\n`;
				case 'comp': {
					const child = write(x[2], x[1]);
					used.push(child);
					return `${i}<${child} />\n`;
				}
				case 'if': return `${i}{#if s.v[${x[1]}]}\n${markup(x[2], i + '\t')}${x[3].length ? `${i}{:else}\n${markup(x[3], i + '\t')}` : ''}${i}{/if}\n`;
				case 'key': return `${i}{#key s.v[${x[1]}]}\n${markup(x[2], i + '\t')}${i}{/key}\n`;
				case 'each': {
					const items = x[1].map(([s, b, k]) => (s === null ? `'${k}'` : `${test([s, b])} && '${k}'`)).join(', ');
					const bodies = Object.entries(x[2]).map(([k, b], j) => `${i}\t{${j ? ':else if' : '#if'} item === '${k}'}\n${markup(b, i + '\t\t')}`).join('');
					return `${i}{#each [${items}].filter(Boolean) as item (item)}\n${bodies}${i}\t{/if}\n${i}{/each}\n`;
				}
			}
		}).join('');
		const m = markup(nodes, '');
		const imports = ['h', 's'].filter((x) => new RegExp(`\\b${x}[(.]`).test(m));
		const script = [
			...(imports.length ? [`\timport { ${imports.join(', ')} } from './page.svelte.js';`] : []),
			...used.map((u) => `\timport ${u} from './${u}.svelte';`), ...(err ? [`\tthrow new Error('boom');`] : [])
		];
		files[`${name}.svelte`] = `${script.length ? `<script>\n${script.join('\n')}\n</script>\n` : ''}${m && script.length ? '\n' : ''}${m}`;
		return name;
	};
	const roots = c.steps.map((s) => (s[0] === 'mount' ? write(s[1], false) : ''));
	return { files, roots };
}
/** @param {any} x */
const q = (x) => (typeof x === 'string' ? `'${x}'` : JSON.stringify(x));

const PAGE = `// Generated by tools/lean-packages/12-events-08.js. Do not edit: regenerate.
import { mount, unmount } from 'svelte';

/** The state variables. */
export const s = $state({ v: [false, false, false] });
let lines = [];
let current = [];
let errors = 0;
let mounted = [];
let nodes = new Map();

/** A handler that records its number, and writes state variables. */
export const h = (label, sets = []) => () => {
	current.push(label);
	for (const [i, value] of sets) s.v[i] = value;
};

const node = (target) => ({ window, document, body: document.body })[target] ?? nodes.get(target);

/** The operations of the test. */
export const page = {
	reset() {
		s.v = [false, false, false];
		[lines, current, errors, mounted, nodes] = [[], [], 0, [], new Map()];
	},
	host(key) {
		const div = document.createElement('div');
		document.body.append(div);
		nodes.set(key, div);
	},
	mount(component, target) {
		try {
			mounted.push(mount(component, { target: node(target) }));
		} catch (error) {
			if (error.message !== 'boom') throw error;
			errors++;
		}
		this.scan();
	},
	unmount(i) {
		unmount(mounted.splice(i, 1)[0]);
	},
	set(i, value) {
		s.v[i] = value;
	},
	/** The elements by key; one that was removed is kept. */
	scan() {
		for (const x of document.querySelectorAll('[data-k]')) nodes.set(Number(x.dataset.k), x);
	},
	/** Dispatches events that do not bubble. */
	fire(target, ...types) {
		for (const type of types) {
			current = [];
			node(target).dispatchEvent(new Event(type));
			lines.push([\`\${target} \${type}:\`, ...current].join(' '));
		}
	},
	/** The dispatches since the last call. */
	take() {
		return lines.splice(0);
	},
	get errors() {
		return errors;
	},
	end() {
		while (mounted.length) this.unmount(0);
	}
};
`;

/** @type {Map<string, string>} */
const files = new Map();
{
	let taken = 0;
	for (const c of cases.splice(0)) {
		const { steps, dead } = resolve(c);
		if (c.name.startsWith('random-') && (dead < 8 || taken++ >= RANDOM)) continue;
		cases.push({ ...c, steps });
	}
	if (taken < RANDOM) throw new Error('too few random programs');
}
for (const c of cases) {
	const { a, b } = run(c.steps);
	if (JSON.stringify(a) !== JSON.stringify(b)) throw new Error(`${c.name}: the expected calls depend on the delay`);
	if (a.broken || !a.finished) throw new Error(`${c.name}: an update throws or does not end`);
	const { files: made, roots } = components(c);
	for (const [name, text] of Object.entries(made)) files.set(`${c.name}/${name}`, text);
	files.set(`${c.name}/page.svelte.js`, PAGE);
	const names = roots.filter(Boolean);
	files.set(`${c.name}/main.svelte`, `<script module>\n\timport { page } from './page.svelte.js';\n${names.map((n) => `\timport ${n} from './${n}.svelte';\n`).join('')}</script>\n\n<script>\n\texport const get = () => ({ page, ${names.join(', ')} });\n</script>\n`);
	/** @type {string[]} */
	const out = [];
	/** @type {string[]} */
	let expected = [];
	let k = 0;
	c.steps.forEach((s, i) => {
		if (s[0] === 'fire') {
			// one call for the consecutive events on one target
			const last = out.at(-1);
			const head = `page.fire(${q(s[1])}, `;
			if (last?.startsWith(head)) out[out.length - 1] = `${last.slice(0, -2)}, ${q(s[2])});`;
			else out.push(`${head}${q(s[2])});`);
			const f = a.fires[k++];
			if (f.type !== s[2]) throw new Error(`${c.name}: another dispatch in the model`);
			expected.push([`${s[1]} ${f.type}:`, ...f.seen].join(' '));
			if (c.steps[i + 1]?.[0] !== 'fire') {
				out.push(`assert.deepEqual(page.take(), [${expected.map(q).join(', ')}]);`);
				expected = [];
			}
		} else if (s[0] === 'mount') out.push(`page.mount(${roots[i]}, ${s[2]});`);
		else if (s[0] === 'flush') out.push('flushSync();', 'page.scan();');
		else out.push(`page.${s[0]}(${s.slice(1).join(', ')});`);
	});
	if (k !== a.fires.length) throw new Error(`${c.name}: dispatches that are not in the test`);
	if (a.errors) out.push(`assert.equal(page.errors, ${a.errors}, 'the calls of mount that threw');`);
	files.set(`${c.name}/test.js`, `// Generated by tools/lean-packages/12-events-08.js from the Lean model of the listeners of media elements
// (formal/lean/SvelteRender/Pkg12Events08*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

// Each line is a dispatch: the target, the type and the numbers of the handlers called.
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${q(`${c.what} (generated from the Lean model; client only: the test mounts the components itself)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: true },

	test({ assert, flushSync, instance }) {
		const { page, ${names.join(', ')} } = instance.get();
		page.reset();
		try {
${out.map((l) => `\t\t\t${l}\n`).join('')}		} finally {
			page.end();
		}
	}
});
`);
}

// ---- write or check ----------------------------------------------------------------------------
/** @param {string} dir @returns {string[]} */
const walk = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const present = new Set(walk(OUT).map((f) => path.relative(OUT, f)));
if (process.argv.includes('--check')) {
	const bad = [];
	for (const [f, text] of files) {
		if (!present.has(f)) bad.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) bad.push(`different: ${f}`);
	}
	for (const f of present) if (!files.has(f)) bad.push(`extra: ${f}`);
	if (bad.length) {
		console.error(`${KEY} is not up to date (run node tools/lean-packages/12-events-08.js):\n${bad.join('\n')}`);
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests are up to date`);
} else {
	for (const f of present) if (!files.has(f)) fs.rmSync(path.join(OUT, f));
	for (const d of present.size ? fs.readdirSync(OUT) : []) if (!cases.some((c) => c.name === d)) fs.rmSync(path.join(OUT, d), { recursive: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${KEY}: ${cases.length} tests written`);
}
