#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-05) for the bindings of
 * `svelte:window` and `svelte:document` from the Lean model
 * (formal/lean/SvelteRender/Pkg16SpecialElements05*.lean, `svelte-model window-bindings`).
 *
 * A test mounts and hydrates a page whose component binds properties of the window and the document, which
 * the page replaces by properties that the test controls. It assigns the variables, changes the properties,
 * dispatches events, and destroys and creates the component. It checks, after each flush,
 * - the variables and the text that shows them;
 * - the properties, which no assignment may change;
 * - the calls of `scrollTo`, with both arguments.
 *
 * `copies` are effects of the script that assign a variable to another when it is not undefined. `firsts` are effects
 * of a component before the elements that record in a variable the value that the variable of a read-only binding has when
 * they run, once. `content` are variables that an attribute, the condition of a block and a derived show.
 *
 * An assignment that scrolls is made 550 ms after the last activity of the binding: an earlier one may be
 * ignored (svelte-window.bind.scroll-write). A call of `scrollTo` with the position that the window has is not
 * recorded: whether the change of a variable by a `scroll` event or by the initial read causes one is implementation-defined.
 *
 *   node tools/lean-packages/16-special-elements-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-16-special-elements-05';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const W = 'svelte-window.bind';
const D = 'svelte-document.bind';
const HYDRATE = 'svelte-window.hydrate';
const WAIT = 550;

/** @typedef {null | undefined | boolean | number | string | { node: number }} Value */
/** @typedef {['assign', number, Value] | ['change', string, Value] | ['move', number, number] | ['resize'] | ['scroll'] | ['document', string, boolean?] | ['wait'] | ['flush'] | ['destroy'] | ['create']} Step */
/** @typedef {{ name: string, spec: string[], what: string, bindings: Record<string, number>, texts: number[], copies?: [number, number][], firsts?: [number, number][], content?: number[], variables: Value[], props: Record<string, Value>, steps: Step[] }} Case */

/** The properties of the document; the others are properties of the window or, for `online`, of the navigator. */
const DOCUMENT = ['activeElement', 'fullscreenElement', 'pointerLockElement', 'visibilityState'];
const SCROLL = ['scrollX', 'scrollY'];
/** @param {number} n */
const node = (n) => ({ node: n });

/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} what @param {Omit<Case, 'name' | 'spec' | 'what'>} x */
const add = (name, spec, what, x) => void cases.push({ name, spec, what, ...x });

// ---- read-only bindings --------------------------------------------------------------------------
const SIZES = { innerWidth: 0, innerHeight: 1, outerWidth: 2, outerHeight: 3, devicePixelRatio: 4 };
const OUTER = [`${W}.outer-width`, `${W}.outer-height`, `${W}.device-pixel-ratio`];
add('sizes', [...OUTER, HYDRATE], 'each size binding of svelte:window takes its own property when the element is instantiated, whatever the variable and the server-rendered text were, and again after each resize event', {
	bindings: SIZES, texts: [0, 1, 2, 3, 4], variables: [1, 2, 3, null, undefined],
	props: { innerWidth: 800, innerHeight: 600, outerWidth: 1024, outerHeight: 768, devicePixelRatio: 1 },
	steps: [
		['change', 'outerWidth', 1200], ['resize'], ['flush'], ['change', 'outerHeight', 900], ['resize'], ['flush'],
		['change', 'devicePixelRatio', 2], ['resize'], ['flush'],
		['change', 'innerWidth', 0], ['change', 'outerWidth', 0], ['change', 'outerHeight', 0], ['change', 'devicePixelRatio', 3], ['resize'], ['flush']
	]
});
add('window-readonly', [`${W}.readonly`, ...OUTER], 'an assignment to the variable of a read-only binding of svelte:window changes the variable, not the property of the window or the navigator, and does not throw; the next event sets the variable again', {
	bindings: { ...SIZES, online: 5 }, texts: [2, 3, 4, 5], variables: [0, 0, 0, 0, 0, false],
	props: { innerWidth: 800, innerHeight: 600, outerWidth: 1024, outerHeight: 768, devicePixelRatio: 1, online: true },
	steps: [
		['assign', 2, 5], ['flush'], ['assign', 3, null], ['assign', 4, undefined], ['flush'], ['assign', 5, false], ['assign', 0, 'wide'], ['assign', 1, -1], ['flush'],
		['resize'], ['flush'], ['assign', 2, 6], ['resize'], ['flush']
	]
});
add('active-element', [`${D}.active-element`], 'bind:activeElement takes document.activeElement when the element is instantiated, after focusin and after a focusout whose relatedTarget is null; a focusout with another relatedTarget is ignored, the focusin that follows it is not', {
	bindings: { activeElement: 0 }, texts: [0], variables: ['none'], props: { activeElement: node(0) },
	steps: [
		['change', 'activeElement', node(1)], ['document', 'focusin'], ['flush'],
		['change', 'activeElement', node(0)], ['document', 'focusout', false], ['flush'],
		['change', 'activeElement', node(2)], ['document', 'focusin'], ['flush'],
		['change', 'activeElement', node(0)], ['document', 'focusout'], ['flush'],
		['change', 'activeElement', null], ['document', 'focusout'], ['flush'],
		['change', 'activeElement', node(3)], ['document', 'focusin', false], ['flush']
	]
});
const DOCS = { activeElement: 0, fullscreenElement: 1, pointerLockElement: 2, visibilityState: 3 };
/** @type {Step[]} */
const DOCUMENT_EVENTS = [['document', 'focusin'], ['document', 'fullscreenchange'], ['document', 'pointerlockchange'], ['document', 'visibilitychange']];
add('document-readonly', [`${D}.readonly`, `${D}.active-element`], 'an assignment to the variable of a binding of svelte:document changes the variable, not the property of the document, and does not throw; the next event sets the variable again', {
	bindings: DOCS, texts: [0, 1, 2, 3], variables: [1, 2, 3, 4],
	props: { activeElement: node(0), fullscreenElement: null, pointerLockElement: node(1), visibilityState: 'visible' },
	steps: [
		['assign', 0, node(3)], ['flush'], ['assign', 1, node(3)], ['assign', 2, null], ['flush'], ['assign', 3, 'hidden'], ['flush'],
		...DOCUMENT_EVENTS, ['flush'], ['assign', 0, undefined], ['assign', 3, 'prerender'], ['flush']
	]
});

// ---- teardown ------------------------------------------------------------------------------------
add('document-teardown', [`${D}.teardown`, `${D}.active-element`, `${D}.readonly`], 'after the component instance is destroyed, no event on the document sets a variable, also after an assignment; a new instance takes the values of that time and listens again', {
	bindings: DOCS, texts: [0, 3], variables: [1, 2, 3, 4],
	props: { activeElement: node(0), fullscreenElement: null, pointerLockElement: null, visibilityState: 'visible' },
	steps: [
		['destroy'], ['flush'],
		['change', 'activeElement', node(1)], ['change', 'fullscreenElement', node(2)], ['change', 'pointerLockElement', node(3)], ['change', 'visibilityState', 'hidden'],
		...DOCUMENT_EVENTS, ['document', 'focusout'], ['flush'], ['assign', 0, 'mine'], ['assign', 3, 'mine'], ...DOCUMENT_EVENTS, ['flush'],
		['create'], ['flush'], ['change', 'activeElement', node(0)], ['change', 'visibilityState', 'visible'], ...DOCUMENT_EVENTS, ['flush']
	]
});
const ALL = { innerWidth: 0, outerWidth: 1, outerHeight: 2, devicePixelRatio: 3, scrollX: 4, scrollY: 5 };
add('window-teardown', [`${W}.teardown`, `${W}.scroll-initial`, `${W}.scroll-event`, ...OUTER], 'after the component instance is destroyed, no resize or scroll event sets a variable, and an assignment to the variable of a scroll binding does not scroll the window; a new instance takes the values of that time, does not scroll to the assigned ones, and listens again', {
	bindings: ALL, texts: [1, 4, 5], variables: [1, 2, 3, 4, 5, 6],
	props: { innerWidth: 800, outerWidth: 1024, outerHeight: 768, devicePixelRatio: 1, scrollX: 7, scrollY: 120 },
	steps: [
		['destroy'], ['flush'], ['change', 'innerWidth', 10], ['change', 'outerWidth', 20], ['change', 'outerHeight', 30], ['change', 'devicePixelRatio', 2], ['move', 40, 50],
		['resize'], ['scroll'], ['flush'], ['wait'], ['assign', 4, 60], ['assign', 5, 70], ['flush'], ['resize'], ['scroll'], ['flush'],
		['create'], ['flush'], ['move', 41, 51], ['change', 'outerWidth', 21], ['resize'], ['scroll'], ['flush']
	]
});

// ---- scroll bindings -----------------------------------------------------------------------------
const XY = { scrollX: 0, scrollY: 1 };
const INITIAL = `${W}.scroll-initial`;
const EVENT = `${W}.scroll-event`;
const WRITE = `${W}.scroll-write`;
add('scroll-initial', [INITIAL, EVENT, HYDRATE], 'bind:scrollX and bind:scrollY take the position of the window when the effects first run, overwriting the initial values and the server-rendered text, without scrolling, and again after each scroll event', {
	bindings: XY, texts: [0, 1], variables: [500, 900], props: { scrollX: 7, scrollY: 120 },
	steps: [['move', 7, 300], ['scroll'], ['flush'], ['move', 90, 300], ['scroll'], ['flush'], ['move', 0, 0], ['scroll'], ['flush'], ['wait'], ['flush']]
});
add('scroll-initial-zero', [INITIAL, WRITE, HYDRATE], 'at the position 0, the initial values of the variables are overwritten without scrolling, also after the time in which the window may be considered to be scrolling', {
	bindings: { scrollY: 0, scrollX: 1 }, texts: [0, 1], variables: [250, 40], props: { scrollX: 0, scrollY: 0 }, steps: [['wait'], ['flush'], ['assign', 0, 250], ['flush']]
});
add('scroll-write-x', [WRITE], 'an assignment to the variable of bind:scrollX scrolls the window to the new value and the current scrollY; null, undefined and the current value do not scroll', {
	bindings: { scrollX: 0 }, texts: [0], variables: [1], props: { scrollX: 7, scrollY: 120 },
	steps: [['wait'], ['assign', 0, 30], ['flush'], ['move', 30, 80], ['scroll'], ['flush'], ['wait'], ['assign', 0, null], ['flush'], ['assign', 0, 0], ['flush'], ['wait'], ['assign', 0, undefined], ['flush'], ['assign', 0, 12], ['flush']]
});
add('scroll-write-y', [WRITE], 'an assignment to the variable of bind:scrollY scrolls the window to the current scrollX and the new value; null, undefined and the current value do not scroll', {
	bindings: { scrollY: 0 }, texts: [0], variables: [null], props: { scrollX: 7, scrollY: 120 },
	steps: [['wait'], ['assign', 0, 120], ['flush'], ['wait'], ['assign', 0, 300], ['flush'], ['wait'], ['assign', 0, undefined], ['flush'], ['assign', 0, null], ['flush'], ['assign', 0, 45], ['flush']]
});
add('scroll-write-both', [WRITE], 'when both scroll variables change in one flush, each binding scrolls once, with the position that the window has at that time on the other axis', {
	bindings: XY, texts: [0, 1], variables: [0, 0], props: { scrollX: 7, scrollY: 120 },
	steps: [['wait'], ['assign', 1, 300], ['assign', 0, 50], ['flush'], ['wait'], ['assign', 0, 60], ['flush'], ['assign', 1, null], ['flush']]
});
add('scroll-write-effect', [WRITE, INITIAL], 'a value that an effect of the program assigns to the variable of bind:scrollY scrolls the window; undefined, which the effect skips, does not', {
	bindings: { scrollY: 0 }, texts: [0], copies: [[1, 0]], variables: [3, undefined], props: { scrollX: 7, scrollY: 120 },
	steps: [['wait'], ['assign', 1, 200], ['flush'], ['wait'], ['assign', 1, undefined], ['flush'], ['assign', 1, 0], ['flush']]
});
add('scroll-new-instance', [INITIAL, WRITE, `${W}.teardown`], 'each instance of the component takes the position once and does not scroll to the value that the variable had; an assignment after it scrolls', {
	bindings: XY, texts: [0, 1], variables: [1, 2], props: { scrollX: 7, scrollY: 120 },
	steps: [['destroy'], ['flush'], ['assign', 0, 800], ['assign', 1, 900], ['flush'], ['create'], ['flush'], ['wait'], ['assign', 1, 900], ['flush'], ['wait'], ['assign', 0, 800], ['flush']]
});
add('scroll-write-moved', [WRITE], 'the position on the other axis is that of the window when the binding scrolls, also when no scroll event has reported it', {
	bindings: { scrollX: 0, outerWidth: 1 }, texts: [0], variables: [1, 2], props: { outerWidth: 1024, scrollX: 7, scrollY: 120 },
	steps: [['wait'], ['move', 7, 333], ['assign', 0, 30], ['flush'], ['wait'], ['move', 31, 444], ['resize'], ['assign', 0, 40], ['flush']]
});
add('instantiation-order', [...OUTER, `${D}.active-element`, HYDRATE], 'the variables of the read-only bindings are the properties since the element is instantiated: an effect of a component before the elements, which runs before all effects of the page, sees them already', {
	bindings: { outerWidth: 0, outerHeight: 1, devicePixelRatio: 2, activeElement: 3 }, texts: [4, 5, 6, 7],
	firsts: [[0, 4], [1, 5], [2, 6], [3, 7]], variables: [1, 2, 3, 4, ...Array(4).fill(undefined)],
	props: { outerWidth: 1024, outerHeight: 768, devicePixelRatio: 1, activeElement: node(1) },
	steps: [
		['change', 'outerWidth', 1100], ['resize'], ['flush'], ['destroy'], ['flush'],
		['change', 'outerWidth', 1200], ['change', 'outerHeight', 800], ['change', 'devicePixelRatio', 2], ['change', 'activeElement', node(2)],
		['create'], ['flush']
	]
});
add('content', [HYDRATE, ...OUTER, INITIAL, EVENT], 'after hydration, an attribute, a block and a derived that depend on a bound value are those of the value read from the window, though the server rendered them, and the other branch of the block, for another value; they follow each event', {
	bindings: { outerWidth: 0, outerHeight: 1, devicePixelRatio: 2, scrollY: 3 }, texts: [0], content: [0, 1, 2, 3], variables: [1, 2000, undefined, 900],
	props: { outerWidth: 1024, outerHeight: 300, devicePixelRatio: 2, scrollX: 0, scrollY: 120 },
	steps: [['change', 'outerWidth', 400], ['change', 'outerHeight', 600], ['resize'], ['flush'], ['move', 0, 700], ['scroll'], ['flush'], ['destroy'], ['flush'], ['change', 'outerWidth', 900], ['create'], ['flush']]
});
add('readonly-no-scroll', [`${W}.readonly`, WRITE], 'an assignment to the variable of a read-only binding does not scroll the window, next to a scroll binding that does', {
	bindings: { outerHeight: 0, scrollY: 1, devicePixelRatio: 2 }, texts: [0, 1, 2], variables: [1, 2, 3], props: { outerHeight: 768, scrollX: 0, scrollY: 10, devicePixelRatio: 1 },
	steps: [['wait'], ['assign', 0, 55], ['assign', 2, 66], ['flush'], ['assign', 1, 77], ['flush']]
});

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
	const r = rng(seed * 15485863);
	const int = (/** @type {number} */ n) => Math.floor(r() * n);
	const names = ['outerWidth', 'outerHeight', 'devicePixelRatio', 'scrollX', 'scrollY', 'activeElement', 'visibilityState'];
	const value = (/** @type {string} */ n) => (n === 'activeElement' ? node(int(4)) : n === 'visibilityState' ? (r() < 0.5 ? 'visible' : 'hidden') : 1 + int(900));
	/** @type {Record<string, number>} */
	const bindings = Object.fromEntries(names.map((n, i) => [n, i]));
	const x = names.length;
	/** @type {Step[]} */
	const steps = [];
	let alive = true;
	let waits = 0;
	for (let i = 0; i < 16; i++) {
		const k = r();
		if (k < 0.4) {
			for (const n of names) if (r() < 0.6 && !SCROLL.includes(n)) steps.push(['change', n, value(n)]);
			steps.push(['resize'], ['document', 'focusin'], ['document', 'visibilitychange']);
		} else if (k < 0.6) steps.push(['move', int(900), int(900)], ['scroll']);
		else if (k < 0.7) {
			// the effect of a new instance must not assign the scroll variable: the initial read has just been made
			if (!alive) steps.push(['assign', x, undefined]);
			steps.push([alive ? 'destroy' : 'create']);
			alive = !alive;
		}
		else if (k < 0.85) steps.push(['assign', [0, 1, 2, 5, 6][int(5)], 1000 + i]);
		else if (waits < 3) {
			waits++;
			steps.push(['wait'], r() < 0.3 ? ['assign', x, 2000 + i] : ['assign', r() < 0.5 ? 3 : 4, r() < 0.2 ? null : 1000 + i]);
		}
		steps.push(['flush']);
	}
	add(`random-${seed}`, [...OUTER, `${D}.active-element`, `${W}.teardown`, `${D}.teardown`, `${W}.readonly`, `${D}.readonly`, INITIAL, EVENT, WRITE, HYDRATE], `random changes, events, assignments, destructions and creations with seven bindings (seed ${seed})`, {
		bindings, texts: names.map((_, i) => i), copies: [[x, 4]], variables: [...names.map((_, i) => i), undefined],
		props: { ...Object.fromEntries(names.map((n) => [n, value(n)])) }, steps
	});
}

// ---- the model ---------------------------------------------------------------------------------
/** @param {any} x */
const q = (x) => JSON.stringify(x);
/** @param {Value} v */
const json = (v) => (v === undefined ? { undefined: true } : v);
/** The text that the template shows for a value. @param {Value} v */
const text = (v) => (v === undefined || v === null ? '' : typeof v === 'object' ? `node ${v.node}` : String(v));
/** The name of a value from the output of the model, as \`page.variables()\` gives it. @param {any} v */
const name = (v) => (v !== null && typeof v === 'object' ? ('node' in v ? `node ${v.node}` : 'undefined') : JSON.stringify(v));

/** The bindings in the order of the template: those of the window, then those of the document. @param {Case} x */
const ordered = (x) => Object.entries(x.bindings).sort(([a], [b]) => Number(DOCUMENT.includes(a)) - Number(DOCUMENT.includes(b)));

/** Runs the model: the state after the first flush and after each step. @param {Case} x @returns {any[]} */
function run(x) {
	let last = 0; // the last activity of a scroll binding, in the time of the model
	let now = 0;
	let alive = true;
	let writes = false; // whether a value that scrolls has been assigned since the last flush
	const vars = [...x.variables];
	const scrolls = (/** @type {number} */ i) => SCROLL.some((n) => x.bindings[n] === i);
	// an effect that assigns a scroll variable when the instance is created: the change may be ignored
	const created = () => {
		if ((x.copies ?? []).some(([a, b]) => scrolls(b) && vars[a] !== undefined)) throw new Error(`${x.name}: a new instance assigns a scroll variable`);
	};
	if ((x.firsts ?? []).some(([a]) => scrolls(a))) throw new Error(`${x.name}: the order of this effect is implementation-defined`);
	created();
	const steps = x.steps.map((s) => {
		if (s[0] === 'assign') vars[s[1]] = s[2];
		if (s[0] === 'create') created();
		if (s[0] === 'destroy' || s[0] === 'create') alive = s[0] === 'create';
		if (s[0] === 'flush' && writes) (last = now), (writes = false);
		if (s[0] === 'wait') return (now += WAIT), ['wait', WAIT];
		if (s[0] === 'scroll' || s[0] === 'create') last = now;
		if (s[0] === 'assign') {
			const scroll = scrolls(s[1]) || (x.copies ?? []).some(([a]) => a === s[1]);
			if (scroll && alive && s[2] !== null && s[2] !== undefined) {
				if (now - last < 500) throw new Error(`${x.name}: an assignment that may be ignored`);
				writes = true;
			}
			return ['assign', s[1], json(s[2])];
		}
		if (s[0] === 'change') return ['change', s[1], json(s[2])];
		if (s[0] === 'resize' || s[0] === 'scroll') return ['fire', 'window', s[0], true];
		if (s[0] === 'document') return ['fire', 'document', s[1], s[2] ?? true];
		return s;
	});
	const input = {
		bindings: ordered(x), texts: x.texts, copies: x.copies ?? [], firsts: x.firsts ?? [], variables: x.variables.map(json),
		props: Object.fromEntries(Object.entries(x.props).map(([n, v]) => [n, json(v)])), server: x.texts.map((i) => text(x.variables[i])), steps
	};
	const model = (/** @type {any} */ i) => JSON.parse(execFileSync(BIN, ['window-bindings'], { input: q(i), encoding: 'utf8' })).steps;
	const out = model(input);
	// the test is the same for a mounted and a hydrated page
	if (q(out) !== q(model({ ...input, server: null }))) throw new Error(`${x.name}: a hydrated page differs from a mounted one`);
	// every call moves the window: the test does not record the others
	let at = [out[0].props.scrollX, out[0].props.scrollY];
	for (const o of out) {
		for (const c of o.calls) {
			if (q(c) === q(at)) throw new Error(`${x.name}: a call that does not move the window`);
			at = c;
		}
		at = [o.props.scrollX, o.props.scrollY];
	}
	return out;
}

// ---- the Svelte program ------------------------------------------------------------------------
/** A string literal. @param {string} s */
const str = (s) => `'${s}'`;
/** @param {Value} v */
const code = (v) => (v === undefined ? 'undefined' : v === null ? 'null' : typeof v === 'object' ? `page.nodes[${v.node}]` : typeof v === 'string' ? str(v) : String(v));

/** @param {Case} x */
const main = (x) => `<script>
	import { host } from './host.js';
	import Child from './Child.svelte';

	host.reset({ ${Object.entries(x.props).map(([n, v]) => `${n}: ${code(v).replace('page.', 'host.')}`).join(', ')} });
	const s = $state({ ${x.variables.map((v, i) => `v${i}: ${code(v)}`).join(', ')} });
	let shown = $state(true);

	export const page = {
		...host,
		variables: () => [${x.variables.map((_, i) => `s.v${i}`).join(', ')}].map(host.name),
		assign: (i, value) => void (s[\`v\${i}\`] = value),
		show: (value) => void (shown = value)
	};
</script>

{#if shown}<Child {s} />{/if}
`;

/** The values above this one show the first branch of a block. */
const LARGE = 500;
/** What an element of `content` shows for a value: the attribute, the branch and the derived. @param {any} v */
const shows = (v) => [typeof v === 'number' ? String(v) : '', ...(typeof v === 'number' && v > LARGE ? ['B', String(v * 2)] : ['I', 'small'])].join(' ');

/** @param {Case} x */
function child(x) {
	const el = (/** @type {string} */ h, /** @type {boolean} */ doc) => {
		const bs = ordered(x).filter(([n]) => DOCUMENT.includes(n) === doc);
		return bs.length ? `<svelte:${h} ${bs.map(([n, i]) => `bind:${n}={() => s.v${i}, (v) => (s.v${i} = v)}`).join(' ')} />\n` : '';
	};
	return `<script>\n\timport { host } from './host.js';\n${x.firsts ? "\timport Probe from './Probe.svelte';\n" : ''}\n\tlet { s } = $props();\n${(x.copies ?? []).map(([a, b]) => `\n\t$effect(() => {\n\t\tif (s.v${a} !== undefined) s.v${b} = s.v${a};\n\t});\n`).join('')}${(x.content ?? []).map((i) => `\n\tconst large${i} = $derived(s.v${i} > ${LARGE});\n\tconst double${i} = $derived(s.v${i} * 2);\n`).join('')}</script>\n\n` +
		(x.firsts ? '<Probe {s} />\n' : '') + el('window', false) + el('document', true) + '\n' + x.texts.map((i) => `<output>{host.text(s.v${i})}</output>\n`).join('') +
		(x.content ?? []).map((i) => `<p title={host.text(s.v${i})}>{#if large${i}}<b>{double${i}}</b>{:else}<i>small</i>{/if}</p>\n`).join('');
}

/** @param {[number, number][]} firsts */
const probe = (firsts) => `<script>
	import { untrack } from 'svelte';

	let { s } = $props();
${firsts.map(([a, b]) => `
	$effect(() => {
		s.v${b} = untrack(() => s.v${a});
	});
`).join('')}</script>
`;

const HOST = `// Generated by tools/lean-packages/16-special-elements-05.js. Do not edit: regenerate.
/** The values of the properties of the window, the navigator and the document, and the calls of \`scrollTo\` that move the window. */
let values = {};
let calls = [];

const client = typeof window !== 'undefined';

/** The nodes that \`activeElement\`, \`fullscreenElement\` and \`pointerLockElement\` can be. */
const nodes = client ? [0, 1, 2, 3].map(() => window.document.createElement('input')) : [];

/** The object that has a property. */
function owner(key) {
	if (key === 'online') return window.navigator;
	return ['activeElement', 'fullscreenElement', 'pointerLockElement', 'visibilityState'].includes(key) ? window.document : window;
}

function scroll_to(x, y) {
	if (x !== null && typeof x === 'object') ({ left: x = window.scrollX, top: y = window.scrollY } = x);
	if (x === window.scrollX && y === window.scrollY) return;
	calls.push([x, y]);
	values.scrollX = x;
	values.scrollY = y;
}

/** The text that the page shows for a value. */
const text = (value) => (value === undefined || value === null ? '' : nodes.includes(value) ? \`node \${nodes.indexOf(value)}\` : String(value));

/** The name of a value. */
const name = (value) => (value === undefined ? 'undefined' : nodes.includes(value) ? text(value) : JSON.stringify(value));

// in a browser these are globals; the conformance environment only has them on the jsdom window
if (client && typeof globalThis.addEventListener !== 'function') {
	globalThis.addEventListener = (...args) => window.addEventListener(...args);
	globalThis.removeEventListener = (...args) => window.removeEventListener(...args);
}

export const host = {
	nodes,
	text,
	name,
	/** Replaces the properties by ones that the test controls. A write to one changes it, so the test sees it. */
	reset(props) {
		if (!client) return;
		values = { ...props };
		calls = [];
		for (const key in props) {
			const property = {
				configurable: true,
				get: () => values[key],
				set: (value) => void (values[key] = value)
			};
			const object = owner(key);
			Object.defineProperty(object, key === 'online' ? 'onLine' : key, property);
			if (object === window && globalThis !== window) Object.defineProperty(globalThis, key, property);
		}
		window.scrollTo = globalThis.scrollTo = scroll_to;
	},
	/** The host changes a property. */
	change: (key, value) => void (values[key] = value),
	props: (...keys) => keys.map((key) => name(owner(key)[key === 'online' ? 'onLine' : key])),
	/** The calls of \`scrollTo\` since the last time. */
	take() {
		const result = calls;
		calls = [];
		return result;
	}
};
`;

/** @param {Case} x @param {any[]} out */
function testBody(x, out) {
	/** @type {string[]} */
	const lines = [];
	const list = (/** @type {string[]} */ xs) => `[${xs.map(str).join(', ')}]`;
	/** @param {string} head @param {string} want @param {string} label */
	const equal = (head, want, label) => void lines.push(`assert.deepEqual(${head}, ${want}, ${str(label)});`);
	/** @type {any[]} */
	let calls = [];
	const keys = Object.keys(x.props);
	const state = (/** @type {any} */ o, /** @type {string} */ when) => {
		lines.push('flushSync();');
		equal('page.variables()', list(o.variables.map(name)), `variables ${when}`);
		if (o.alive) equal('texts()', list(o.texts), `texts ${when}`);
		if (o.alive && x.content) equal('content()', list(x.content.map((i) => shows(o.variables[i]))), `content ${when}`);
		equal(`page.props(${keys.map(str).join(', ')})`, list(keys.map((k) => name(o.props[k]))), `properties ${when}`);
		equal('page.take()', q(calls).replaceAll(',', ', '), `calls of scrollTo ${when}`);
		calls = [];
	};
	state(out[0], 'at first');
	x.steps.forEach((s, n) => {
		const o = out[n + 1];
		calls.push(...o.calls);
		if (s[0] === 'assign') lines.push(`page.assign(${s[1]}, ${code(s[2])});`);
		else if (s[0] === 'change') lines.push(`page.change(${str(s[1])}, ${code(s[2])});`);
		else if (s[0] === 'move') lines.push(`page.change('scrollX', ${s[1]});`, `page.change('scrollY', ${s[2]});`);
		else if (s[0] === 'resize' || s[0] === 'scroll') lines.push(`window.dispatchEvent(new window.Event(${str(s[0])}));`);
		else if (s[0] === 'document') {
			if (s[1].startsWith('focus')) lines.push(`document.dispatchEvent(new window.FocusEvent(${str(s[1])}, { bubbles: true, relatedTarget: ${s[2] === false ? 'page.nodes[2]' : 'null'} }));`);
			else lines.push(`document.dispatchEvent(new window.Event(${str(s[1])}));`);
		} else if (s[0] === 'wait') lines.push(`await wait();`);
		else if (s[0] === 'destroy') lines.push('page.show(false);');
		else if (s[0] === 'create') lines.push('page.show(true);');
		else state(o, `after step ${n}`);
	});
	const has = (/** @type {string} */ t) => lines.some((l) => l.includes(t));
	const body = [
		'const { page } = instance;',
		"const texts = () => [...target.querySelectorAll('output')].map((e) => e.textContent);",
		...(x.content ? ["const content = () => [...target.querySelectorAll('p')].map((e) => `${e.title} ${e.firstElementChild.nodeName} ${e.firstElementChild.textContent}`);"] : []),
		...(has('wait()') ? [`const wait = () => new Promise((f) => setTimeout(f, ${WAIT}));`] : []),
		...lines
	];
	const args = ['target', 'assert', ...(has('document.') ? ['document'] : []), ...(has('window.') ? ['window'] : []), 'flushSync', 'instance'];
	return `\t${has('await') ? 'async ' : ''}test({ ${args.join(', ')} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}\n`;
}

// ---- output ------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
let results = 0;
for (const x of cases) {
	const out = run(x);
	results += out.length;
	files.set(`${x.name}/main.svelte`, main(x));
	files.set(`${x.name}/Child.svelte`, child(x));
	if (x.firsts) files.set(`${x.name}/Probe.svelte`, probe(x.firsts));
	files.set(`${x.name}/host.js`, HOST);
	files.set(
		`${x.name}/test.js`,
		'// Generated by tools/lean-packages/16-special-elements-05.js from the Lean model of the bindings of svelte:window\n' +
			'// and svelte:document (formal/lean/SvelteRender/Pkg16SpecialElements05*.lean, Annex D). Do not edit: regenerate.\n' +
			"import { defineTest } from '#harness';\n\n" +
			`export default defineTest({\n\tspec: ${q(x.spec)},\n` +
			`\tdescription: ${q(`${x.what} (generated from the Lean model; client and hydrate only: the server renders nothing for these elements)`)},\n` +
			`\tkind: 'runtime',\n\tisolate: true, // the test replaces properties of the window and the document\n\tmodes: ['client', 'hydrate'],\n\tcompileOptions: { runes: true },\n\n${testBody(x, out)}});\n`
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
	for (const [file, content] of files) {
		const p = path.join(OUT, file);
		if (!fs.existsSync(p)) problems.push(`missing: ${file}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${file}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [file, content] of files) {
		const p = path.join(OUT, file);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, content);
	}
	console.log(q({ tests: cases.length, results }));
}
