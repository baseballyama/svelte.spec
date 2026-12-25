#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-12-events-01) for delegation roots
 * (sec-event-delegation) from the Lean model of a document with delegation roots, shadow trees and
 * Event objects that are dispatched more than once (formal/lean/SvelteRender/Pkg12Events01*.lean,
 * `svelte-model event-document`):
 *
 * - path-*: the order of delegated handlers, managed and native listeners along one path
 *   (event.delegate.path-order);
 * - nested-*: components mounted into elements and shadow roots of others (event.delegate.nested-roots);
 * - shadow-*: a ShadowRoot as the mount target, open and closed, for composed and other events
 *   (event.delegate.shadow-root);
 * - redispatch-*: the same Event object dispatched again (event.delegate.redispatch);
 * - outside-*: elements moved out of the mount target (event.delegate.outside-root);
 * - late-*: types registered after the roots were created, through a dynamic import and through a
 *   spread attribute (event.delegate.late-registration);
 * - listener-*: listeners of user code on the mount target (event.delegate.root-listener-order);
 * - random-*: random pages and operations.
 *
 * Every case is a list of operations. The script translates it to the operations of the model, which
 * gives the calls of each dispatch, and to a Svelte program with a test that performs them.
 *
 * Some outside-* and listener-* cases also run in the hydrate mode (delegation roots that `hydrate`
 * creates). `late-document` and `listener-document` mount a component with the document as its target.
 *
 * Not generated, because the reference has known defects or the specification leaves them open:
 * a composed event that leaves a closed shadow root with a delegation root when the host has a delegated
 * handler (sec-annex-f-delegate-path), a component inside one whose target is the document (step 7.b of
 * sec-dispatchdelegated), and a new dispatch of an Event object whose last dispatch did not
 * reach the document or was stopped (sec-annex-e-events). The script checks these restrictions.
 *
 *   node tools/lean-packages/12-events-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-12-events-01';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const PATH = 'event.delegate.path-order';
const NESTED = 'event.delegate.nested-roots';
const SHADOW = 'event.delegate.shadow-root';
const AGAIN = 'event.delegate.redispatch';
const OUTSIDE = 'event.delegate.outside-root';
const LATE = 'event.delegate.late-registration';
const LISTENER = 'event.delegate.root-listener-order';
const STOP = 'event.delegate.stop';

/**
 * An element of a component. `on`: its event attributes, by type; the value is what the handler does
 * besides logging the name of the element and, unless it is `click`, the type.
 * @typedef {'' | 'stop' | 'imm'} Eff
 * @typedef {{ n: string, tag: string, on: Record<string, Eff>, spread?: string, kids: El[] }} El
 */
/**
 * @param {string} n @param {string | string[] | Record<string, Eff> | null} [on] @param {El[]} [kids] @param {string} [tag]
 * @returns {El}
 */
function el(n, on = 'click', kids = [], tag = 'div') {
	const types = on === null ? {} : typeof on === 'string' ? { [on]: '' } : Array.isArray(on) ? Object.fromEntries(on.map((t) => [t, ''])) : on;
	return { n, tag, on: /** @type {Record<string, Eff>} */ (types), kids };
}

/**
 * Operations. `mount`: mounts the component `app` into a node; into `document`, before a new text node
 * at the end of the body. `render`: Main renders the component `app` after its content, so no delegation
 * root is created. `shadow`: attaches a shadow root, named
 * `name`. `div`: creates an element. `move`, `detach`, `disable`: user code changes the page. `listen`:
 * `addEventListener`; `on`: the `on` function. `spread`: gives the element of a component with a spread
 * attribute a handler. `fire`: dispatches the Event object number `ev`.
 * @typedef {['mount', string, string] | ['render', string] | ['unmount', string] | ['shadow', string, string, 'open' | 'closed']
 *   | ['div', string, string] | ['move', string, string] | ['disable', string]
 *   | ['listen' | 'on', string, string, string, { capture?: boolean, eff?: Eff }?]
 *   | ['spread', string, string]
 *   | ['fire', number, string, string, { composed?: boolean, bubbles?: boolean }?]} Step
 * @typedef {{ name: string, spec: string[], what: string, apps: Record<string, El[]>, late?: string[], hydrate?: boolean | 'only', steps: Step[] }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} what @param {Record<string, El[]>} apps @param {Step[]} steps @param {string[]} [late] @param {boolean | 'only'} [hydrate] also in the hydrate mode, or only there */
const add = (name, spec, what, apps, steps, late, hydrate) => cases.push({ name, spec, what, apps, steps, late, hydrate });

// ---- directed cases ----------------------------------------------------------------------------
{
	/** @returns {El[]} */
	const chain = (/** @type {Record<string, Eff>[]} */ ...on) => [on.reduceRight((/** @type {El[]} */ kids, o, i) => [el('abcdefg'[i], o, kids)], [])[0]];
	const C = { click: /** @type {Eff} */ ('') };

	add('path-plain', [PATH], 'the handlers of all ancestors run from the target outwards', { Main: chain(C, C, {}, C, C) }, [['fire', 1, 'e', 'click'], ['fire', 2, 'c', 'click']]);
	add('path-managed', [PATH], 'managed listeners on two ancestors split the walk, and no handler runs twice', { Main: chain(C, C, C, C) }, [
		['on', 'b', 'click', 'managed b'], ['on', 'c', 'click', 'managed c'], ['on', 'b', 'click', 'managed b 2'], ['fire', 1, 'd', 'click']
	]);
	add('path-native', [PATH], 'native listeners run before the walk of the delegation root', { Main: chain(C, C, C) }, [
		['listen', 'b', 'click', 'native b'], ['listen', 'a', 'click', 'capture a', { capture: true }], ['fire', 1, 'c', 'click']
	]);
	add('path-stop', [PATH], 'a delegated handler that stops propagation ends the walk', { Main: chain(C, { click: 'stop' }, C) }, [['on', 'a', 'click', 'managed a'], ['fire', 1, 'c', 'click']]);
	add('path-stop-managed', [PATH], 'a managed listener that stops propagation ends the dispatch at its node', { Main: chain(C, C, C) }, [
		['on', 'b', 'click', 'managed b', { eff: 'stop' }], ['on', 'b', 'click', 'managed b 2'], ['fire', 1, 'c', 'click']
	]);
	add('path-document', [PATH], 'managed listeners on the document and the window run after all delegated handlers', { Main: chain(C, C) }, [
		['on', 'document', 'click', 'managed document'], ['on', 'window', 'click', 'managed window'], ['fire', 1, 'b', 'click']
	]);

	const inner = [el('x', 'click', [el('y', 'click')])];
	const inner2 = [el('p', 'click', [el('q', 'click')])];
	add('nested-two', [NESTED, PATH], 'a component mounted into an element of another one', { Main: chain(C, C), Inner: inner }, [['mount', 'Inner', 'b'], ['fire', 1, 'y', 'click'], ['fire', 2, 'b', 'click']]);
	add('nested-three', [NESTED, PATH], 'three components mounted into each other', { Main: chain(C, C), Inner: inner, Inner2: inner2 }, [
		['mount', 'Inner', 'b'], ['mount', 'Inner2', 'y'], ['fire', 1, 'q', 'click'], ['unmount', 'Inner2'], ['fire', 2, 'y', 'click']
	]);
	add('nested-managed', [NESTED, PATH], 'managed listeners at an inner mount target and beyond it', { Main: chain(C, C, C), Inner: inner }, [
		['on', 'c', 'click', 'managed c before'], ['mount', 'Inner', 'c'], ['on', 'c', 'click', 'managed c after'], ['on', 'a', 'click', 'managed a'], ['fire', 1, 'y', 'click']
	]);
	add('nested-same-target', [NESTED, LATE], 'two components mounted into the same element; after one is unmounted, the root still listens (an outer listener keeps the event from the document)', { Main: chain({}, {}), Inner: inner, Inner2: inner2 }, [
		['listen', 'a', 'click', 'outer', { eff: 'stop' }], ['mount', 'Inner', 'b'], ['mount', 'Inner2', 'b'], ['fire', 1, 'y', 'click'], ['unmount', 'Inner'], ['fire', 2, 'q', 'click']
	]);
	for (const mode of /** @type {const} */ (['open', 'closed'])) {
		add(`nested-shadow-${mode}`, [NESTED, SHADOW, PATH], `a component in ${mode === 'open' ? 'an open' : 'a closed'} shadow root whose host belongs to another component`, { Main: [el('a', 'click', [el('b', 'click', [el('host', mode === 'open' ? 'click' : null)])])], Inner: inner }, [
			['shadow', 'host', 'root', mode], ['mount', 'Inner', 'root'], ['fire', 1, 'y', 'click', { composed: true }], ['fire', 2, 'y', 'click']
		]);
		add(`shadow-${mode}`, [SHADOW], `a ShadowRoot (${mode}) as the mount target; its host is not in a component`, { Main: chain({}), Inner: [el('x', 'click', [el('y', 'click', [el('z', null)])])] }, [
			['div', 'host', 'body'], ['shadow', 'host', 'root', mode], ['mount', 'Inner', 'root'],
			['fire', 1, 'y', 'click'], ['fire', 2, 'y', 'click', { composed: true }], ['fire', 3, 'z', 'click'], ['fire', 4, 'x', 'click', { composed: true }]
		]);
		add(`shadow-element-${mode}`, [SHADOW, NESTED], `an element in ${mode === 'open' ? 'an open' : 'a closed'} shadow tree as the mount target, inside another component`, { Main: [el('a', 'click', [el('host', null)])], Inner: inner }, [
			['shadow', 'host', 'root', mode], ['div', 'box', 'root'], ['mount', 'Inner', 'box'], ['fire', 1, 'y', 'click'], ['fire', 2, 'y', 'click', { composed: true }]
		]);
		add(`shadow-in-shadow-${mode}`, [SHADOW, NESTED], `a shadow root (${mode}) inside another shadow root, each the target of a component`, { Main: [el('a', 'click', [el('host', null)])], Inner: [el('x', 'click', [el('host2', null)])], Inner2: inner2 }, [
			['shadow', 'host', 'root', mode], ['mount', 'Inner', 'root'], ['shadow', 'host2', 'root2', mode], ['mount', 'Inner2', 'root2'],
			['fire', 1, 'q', 'click', { composed: true }], ['fire', 2, 'q', 'click']
		]);
	}

	add('redispatch-same', [AGAIN], 'the same event object dispatched three times on one element', { Main: chain(C, C) }, [['fire', 1, 'b', 'click'], ['fire', 1, 'b', 'click'], ['fire', 1, 'b', 'click']]);
	add('redispatch-other', [AGAIN], 'the same event object dispatched on another element', { Main: [el('a', 'click', [el('b', 'click'), el('c', 'click', [el('d', 'click')])])] }, [['fire', 1, 'b', 'click'], ['fire', 1, 'd', 'click'], ['fire', 1, 'a', 'click']]);
	add('redispatch-other-root', [AGAIN, NESTED], 'the same event object dispatched on elements of different components', { Main: chain(C, C), Inner: inner, Inner2: inner2 }, [
		['mount', 'Inner', 'b'], ['div', 'box', 'body'], ['mount', 'Inner2', 'box'], ['fire', 1, 'y', 'click'], ['fire', 1, 'q', 'click'], ['fire', 1, 'b', 'click'], ['fire', 1, 'y', 'click']
	]);
	add('redispatch-managed', [AGAIN], 'the same event object with managed listeners on an ancestor, the document and the window', { Main: chain(C, C) }, [
		['on', 'a', 'click', 'managed a'], ['on', 'document', 'click', 'managed document'], ['on', 'window', 'click', 'managed window'], ['fire', 1, 'b', 'click'], ['fire', 1, 'b', 'click']
	]);
	add('redispatch-shadow', [AGAIN, SHADOW], 'the same composed event object dispatched twice in a shadow root', { Main: [el('a', 'click', [el('host', 'click')])], Inner: inner }, [
		['shadow', 'host', 'root', 'open'], ['mount', 'Inner', 'root'], ['fire', 1, 'y', 'click', { composed: true }], ['fire', 1, 'y', 'click', { composed: true }]
	]);

	add('outside-body', [OUTSIDE], 'an element moved to the body', { Main: [el('a', 'click', [el('b', 'click', [el('c', 'click')])])] }, [['fire', 1, 'c', 'click'], ['move', 'c', 'body'], ['fire', 2, 'c', 'click'], ['move', 'b', 'body'], ['fire', 3, 'b', 'click']], undefined, true);
	add('outside-stop', [OUTSIDE, STOP], 'the handler of a moved element runs when it stops propagation itself, and when the handler of its new parent does', { Main: [el('a', 'click', [el('b', { click: 'stop' }), el('c', 'click')])], Inner: [el('x', 'click', [el('y', { click: 'stop' })])] }, [
		['listen', 'document', 'click', 'document'], ['move', 'b', 'body'], ['fire', 1, 'b', 'click'], ['div', 'box', 'body'], ['mount', 'Inner', 'box'], ['move', 'c', 'y'], ['fire', 2, 'c', 'click']
	], undefined, true);
	add('outside-back', [OUTSIDE], 'an element moved to a new element and back into its component', { Main: [el('a', 'click', [el('b', 'click')])] }, [
		['div', 'box', 'body'], ['move', 'b', 'box'], ['fire', 1, 'b', 'click'], ['move', 'b', 'a'], ['fire', 2, 'b', 'click']
	]);
	add('outside-other', [OUTSIDE, NESTED], 'an element moved into an element of another component', { Main: chain(C, C), Inner: inner }, [
		['div', 'box', 'body'], ['mount', 'Inner', 'box'], ['move', 'b', 'y'], ['fire', 1, 'b', 'click'], ['unmount', 'Inner'], ['div', 'box2', 'body'], ['move', 'b', 'box2'], ['fire', 2, 'b', 'click']
	]);
	add('outside-disabled', [OUTSIDE], 'a moved element with a truthy disabled property is the target of the event', { Main: [el('a', 'click', [el('b', 'click')])] }, [['disable', 'b'], ['move', 'b', 'body'], ['fire', 1, 'b', 'click']]);
	add('outside-mount-target', [OUTSIDE, NESTED], 'a moved element that is itself the mount target of another component', { Main: [el('a', 'click', [el('b', 'click')])], Inner: inner }, [['mount', 'Inner', 'b'], ['move', 'b', 'body'], ['fire', 1, 'b', 'click']]);
	add('outside-native', [OUTSIDE], 'a moved element with native and managed listeners', { Main: [el('a', 'click', [el('b', 'click')])] }, [
		['listen', 'b', 'click', 'native b'], ['on', 'b', 'click', 'managed b'], ['move', 'b', 'body'], ['on', 'document', 'click', 'managed document'], ['fire', 1, 'b', 'click']
	]);

	for (const type of ['beforeinput', 'dblclick', 'contextmenu', 'focusin', 'keyup', 'mouseover', 'pointerdown', 'touchstart']) {
		add(`late-import-${type}`, [LATE], `${type} is first registered by a component whose module is imported after the only root was created, and that is rendered below that root (an outer listener keeps the event from the document)`, { Main: chain(C, C), Late: [el('x', type, [el('y', type)])] }, [
			['listen', 'body', type, 'outer', { eff: 'stop' }], ['render', 'Late'], ['fire', 1, 'y', type], ['fire', 2, 'b', 'click']
		], ['Late']);
	}
	add('late-mount', [LATE, NESTED], 'a type first registered by a component whose module is imported late and that is mounted into an element of another one', { Main: chain(C, C), Late: [el('x', 'dblclick', [el('y', 'dblclick')])] }, [
		['listen', 'a', 'dblclick', 'outer', { eff: 'stop' }], ['mount', 'Late', 'b'], ['fire', 1, 'y', 'dblclick'], ['fire', 2, 'b', 'click']
	], ['Late']);
	add('late-shadow', [LATE, SHADOW], 'a type registered after a component was mounted into a ShadowRoot, and used by an element that is moved there', { Main: chain({}, C), Inner: inner, Late: [el('l', 'dblclick', [el('m', 'dblclick')])] }, [
		['shadow', 'a', 'root', 'closed'], ['mount', 'Inner', 'root'], ['render', 'Late'], ['move', 'l', 'y'], ['fire', 1, 'm', 'dblclick']
	], ['Late']);
	add('late-stop', [LATE, STOP], 'a type registered late, with a handler that stops propagation', { Main: chain(C, C), Late: [el('x', 'dblclick', [el('y', { dblclick: 'stop' }, [el('z', 'dblclick')])])] }, [
		['mount', 'Late', 'b'], ['fire', 1, 'z', 'dblclick'], ['fire', 2, 'x', 'dblclick']
	], ['Late']);
	add('late-document', [LATE], 'a type first registered by a component that is mounted into the document', { Main: chain(C, C), Late: [el('x', 'dblclick', [el('y', 'dblclick', [el('z', null)])])] }, [
		['mount', 'Late', 'document'], ['fire', 1, 'z', 'dblclick'], ['fire', 2, 'y', 'dblclick', { composed: true }]
	], ['Late']);
	add('late-old-root', [LATE, NESTED], 'a type registered after three roots were created, and used in a component that is mounted into each of them', { Main: chain(C, C), Inner: inner, Late: [el('l', 'dblclick', [el('m', ['click', 'dblclick'])])] }, [
		['mount', 'Inner', 'b'], ['mount', 'Late', 'y'], ['fire', 1, 'm', 'dblclick'], ['fire', 2, 'm', 'click'], ['move', 'l', 'a'], ['fire', 3, 'm', 'dblclick']
	], ['Late']);
	{
		const s = el('s', null, [el('t', null)]);
		s.spread = 'keydown';
		add('late-spread', [LATE], 'keydown is first registered when it appears in the object of a spread attribute; no listener outside the mount target sees the event', { Main: [s] }, [['fire', 1, 't', 'keydown'], ['listen', 'body', 'keydown', 'body'], ['spread', 's', 'keydown'], ['fire', 2, 't', 'keydown'], ['fire', 3, 's', 'keydown']]);
		const u = el('u', 'click', [el('v', null)]);
		u.spread = 'mouseup';
		add('late-spread-nested', [LATE, NESTED], 'mouseup is first registered by a spread attribute in an inner component', { Main: chain(C, C), Inner: [u] }, [
			['mount', 'Inner', 'b'], ['spread', 'u', 'mouseup'], ['fire', 1, 'v', 'mouseup'], ['fire', 2, 'v', 'click']
		]);
	}

	add('listener-after', [LISTENER], 'listeners that user code adds to the mount target after mount run after the delegated handlers', { Main: chain(C, C) }, [
		['listen', 'target', 'click', 'user'], ['listen', 'target', 'click', 'capture', { capture: true }], ['listen', 'target', 'click', 'user 2'], ['fire', 1, 'b', 'click']
	], undefined, true);
	add('listener-stop', [LISTENER, STOP], 'listeners that user code adds to the mount target run after a delegated handler that stops propagation', { Main: chain(C, { click: 'stop' }, C) }, [
		['listen', 'target', 'click', 'user'], ['listen', 'document', 'click', 'document'], ['fire', 1, 'c', 'click'], ['fire', 2, 'a', 'click']
	], undefined, true);
	add('listener-user-stop', [LISTENER], 'listeners at the mount target that stop propagation, before and after the delegation listener', { Main: chain({}, {}), Inner: inner }, [
		['listen', 'b', 'click', 'before', { eff: 'stop' }], ['mount', 'Inner', 'b'], ['listen', 'b', 'click', 'after', { eff: 'stop' }], ['listen', 'b', 'click', 'after 2'], ['fire', 1, 'y', 'click']
	]);
	add('listener-document', [LISTENER], 'a listener that user code adds to the document after a component was mounted into the document', { Main: chain(C), Inner: inner }, [
		['mount', 'Inner', 'document'], ['listen', 'document', 'click', 'user'], ['fire', 1, 'y', 'click'], ['fire', 2, 'a', 'click']
	]);
	add('listener-shadow', [LISTENER, SHADOW], 'a listener added to a ShadowRoot after a component was mounted into it', { Main: chain(C), Inner: inner }, [
		['shadow', 'a', 'root', 'open'], ['mount', 'Inner', 'root'], ['listen', 'root', 'click', 'user'], ['fire', 1, 'y', 'click'], ['fire', 2, 'y', 'click', { composed: true }]
	]);
	add('listener-before-mount', [LISTENER], 'a listener added before the component was mounted into the element, and one added after', { Main: chain(C, {}), Inner: inner }, [
		['listen', 'b', 'click', 'before'], ['mount', 'Inner', 'b'], ['listen', 'b', 'click', 'after'], ['fire', 1, 'y', 'click']
	]);
	add('listener-late', [LISTENER, LATE], 'a listener added before the type was registered runs before the delegated handlers, and one added after it runs after them', { Main: chain(C, C), Late: [el('x', 'dblclick', [el('y', 'dblclick')])] }, [
		['listen', 'target', 'dblclick', 'early'], ['mount', 'Late', 'target'], ['listen', 'target', 'dblclick', 'late'], ['fire', 1, 'y', 'dblclick']
	], ['Late']);
	add('listener-late-hydrate', [LISTENER, LATE], 'a listener added after hydrate and before the type was registered, and one added after it, with one delegation root', { Main: chain(C, C), Late: [el('x', 'dblclick', [el('y', 'dblclick')])] }, [
		['listen', 'target', 'dblclick', 'early'], ['render', 'Late'], ['listen', 'target', 'dblclick', 'late'], ['fire', 1, 'y', 'dblclick']
	], ['Late'], 'only');
	add('listener-late-managed', [LISTENER, LATE, 'event.delegate.managed-boundary'], 'a managed listener added to the mount target before the listener of user code runs the delegated handlers first', { Main: chain(C, C), Late: [el('x', 'dblclick', [el('y', 'dblclick')])] }, [
		['on', 'target', 'dblclick', 'managed'], ['listen', 'target', 'dblclick', 'early'], ['mount', 'Late', 'target'], ['fire', 1, 'y', 'dblclick']
	], ['Late']);
	add('listener-late-render', [LISTENER, LATE], 'a listener added after mount and before the type was registered, and one added after it, with one delegation root', { Main: chain(C, C), Late: [el('x', 'dblclick', [el('y', 'dblclick')])] }, [
		['listen', 'target', 'dblclick', 'early'], ['render', 'Late'], ['listen', 'target', 'dblclick', 'late'], ['fire', 1, 'y', 'dblclick']
	], ['Late']);
	add('listener-late-inner', [LISTENER, LATE, NESTED], 'a type registered by a component in an inner root: the handlers of the inner root run before the listener on the outer mount target', { Main: chain(C, C), Late: [el('x', 'mouseout', [el('y', 'mouseout')])] }, [
		['listen', 'target', 'mouseout', 'early'], ['mount', 'Late', 'b'], ['fire', 1, 'y', 'mouseout']
	], ['Late']);
	{
		const s = el('s', null, [el('t', null)]);
		s.spread = 'change';
		add('listener-late-spread', [LISTENER, LATE], 'a listener added before a spread attribute registers the type', { Main: [s] }, [['listen', 'target', 'change', 'early'], ['spread', 's', 'change'], ['listen', 'target', 'change', 'late'], ['fire', 1, 't', 'change']]);
	}
}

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
for (let seed = 1; seed <= 40; seed++) {
	const r = rng(seed * 7919);
	const int = (/** @type {number} */ n) => Math.floor(r() * n);
	const pick = (/** @type {any[]} */ xs) => xs[int(xs.length)];
	let k = 0;
	const stops = seed % 4 === 0;
	/** @param {number} depth @returns {El} */
	const tree = (depth) => {
		const on = r() < 0.7 ? { click: /** @type {Eff} */ (stops && r() < 0.12 ? pick(['stop', 'imm']) : '') } : {};
		return el(`e${++k}`, on, depth === 0 ? [] : Array.from({ length: 1 + int(2) }, () => tree(depth - 1)), pick(['div', 'section', 'article']));
	};
	/** @type {Record<string, El[]>} */
	const apps = { Main: [tree(2)] };
	const names = (/** @type {El[]} */ els) => els.flatMap((/** @type {El} */ e) => /** @type {El[]} */ ([e, .../** @type {El[]} */ (names(e.kids))]));
	let all = names(apps.Main);
	/** @type {Step[]} */
	const steps = [];
	const used = new Set();
	const listeners = () => {
		const e = pick(all);
		steps.push([r() < 0.6 ? 'on' : 'listen', e.n, 'click', `${e.n} listener ${steps.length}`, { capture: r() < 0.2, eff: stops && r() < 0.15 ? 'stop' : '' }]);
	};
	for (let i = 1; i <= 1 + int(3); i++) {
		if (r() < 0.5) listeners();
		apps[`App${i}`] = [tree(1 + int(2))];
		const free = all.filter((e) => !used.has(e.n));
		const shadow = r() < 0.5;
		const closed = shadow && r() < 0.5;
		// the host of a closed shadow root has no delegated handler (sec-annex-f-delegate-path)
		const hosts = closed ? free.filter((e) => !('click' in e.on)) : free;
		const host = pick(hosts.length ? hosts : free);
		used.add(host.n);
		if (shadow) {
			steps.push(['shadow', host.n, `root${i}`, closed && hosts.length ? 'closed' : 'open']);
			steps.push(['mount', `App${i}`, `root${i}`]);
		} else steps.push(['mount', `App${i}`, host.n]);
		all = [...all, ...names(apps[`App${i}`])];
	}
	for (let i = 0; i < 2; i++) listeners();
	steps.push(['listen', 'target', 'click', 'user']);
	for (let i = 1; i <= 4; i++) steps.push(['fire', i, pick(all).n, 'click', { composed: r() < 0.7, bubbles: r() < 0.9 }]);
	const leaves = all.filter((e) => e.kids.length === 0 && !used.has(e.n));
	if (leaves.length) {
		const m = pick(leaves).n;
		steps.push(['move', m, r() < 0.5 ? 'body' : apps.Main[0].n], ['fire', 10, m, 'click', { composed: true }]);
	}
	if (!stops) {
		const [x, y] = [pick(all).n, pick(all).n];
		steps.push(['fire', 11, x, 'click', { composed: true }], ['fire', 11, y, 'click', { composed: true }]);
	}
	add(`random-${String(seed).padStart(2, '0')}`, [PATH, NESTED], `random page and operations (seed ${seed})`, apps, steps);
}

// ---- the operations of the model ---------------------------------------------------------------
/** The nodes that exist before the component: the document, the window, `html`, `body` and `main`. */
const FIXED = { document: 0, window: 1, html: 2, body: 3, target: 4 };
/** @param {El[]} els @returns {El[]} */
const flat = (els) => els.flatMap((e) => [e, ...flat(e.kids)]);
const label = (/** @type {string} */ n, /** @type {string} */ type) => (type === 'click' ? n : `${n} ${type}`);
const handler = (/** @type {string} */ name, /** @type {Eff} */ eff) => ({ name, stop: eff === 'stop', imm: eff === 'imm' });

/** @param {Case} c */
function toModel(c) {
	/** @type {Map<string, number>} */
	const id = new Map(Object.entries(FIXED));
	let size = 2;
	/** @type {any[]} */
	const ops = [];
	const of = (/** @type {string} */ n) => {
		const v = id.get(n);
		if (v === undefined) throw new Error(`${c.name}: no node ${n}`);
		return v;
	};
	const create = (/** @type {string} */ n, /** @type {number} */ parent) => {
		id.set(n, size++);
		ops.push(['create'], ['insert', of(n), parent]);
	};
	const types = (/** @type {string} */ app) => flat(c.apps[app]).flatMap((e) => Object.keys(e.on));
	const content = (/** @type {El[]} */ els, /** @type {number} */ parent) => {
		for (const e of els) {
			create(e.n, parent);
			for (const [t, eff] of Object.entries(e.on)) ops.push(['delegate', of(e.n), t, handler(label(e.n, t), eff)]);
			content(e.kids, of(e.n));
		}
	};
	const mount = (/** @type {string} */ app, /** @type {string} */ at) => {
		content(c.apps[app], of(at === 'document' ? 'body' : at));
		ops.push(['mount', of(at)]);
		where.set(app, at);
	};
	/** @type {Map<string, string>} */
	const where = new Map();
	create('html', 0);
	create('body', FIXED.html);
	create('target', FIXED.body);
	// the modules of the components that main.svelte imports register their types
	for (const app of Object.keys(c.apps)) if (!c.late?.includes(app)) for (const t of types(app)) ops.push(['register', t]);
	mount('Main', 'target');
	for (const s of c.steps) {
		switch (s[0]) {
			case 'mount':
				for (const t of types(s[1])) ops.push(['register', t]);
				mount(s[1], s[2]);
				break;
			case 'render':
				for (const t of types(s[1])) ops.push(['register', t]);
				content(c.apps[s[1]], FIXED.target);
				break;
			case 'unmount':
				ops.push(['unmount', of(/** @type {string} */ (where.get(s[1])))]);
				for (const e of c.apps[s[1]]) ops.push(['remove', of(e.n)]);
				break;
			case 'shadow':
				ops.push(['attachShadow', of(s[1]), s[3] === 'closed']);
				id.set(s[2], size++);
				break;
			case 'div':
				create(s[1], of(s[2]));
				break;
			case 'move':
				ops.push(['insert', of(s[1]), of(s[2])]);
				break;
			case 'disable':
				ops.push(['disable', of(s[1]), true]);
				break;
			case 'listen':
			case 'on':
				ops.push([s[0] === 'on' ? 'managed' : 'native', of(s[1]), s[2], !!s[4]?.capture, handler(s[3], s[4]?.eff ?? '')]);
				break;
			case 'spread':
				ops.push(['delegate', of(s[1]), s[2], handler(label(s[1], s[2]), '')]);
				break;
			case 'fire':
				ops.push(['dispatch', s[1], of(s[2]), s[3], !!s[4]?.composed, s[4]?.bubbles ?? true]);
		}
	}
	return ops;
}

// ---- the Svelte program ------------------------------------------------------------------------
/** @param {El[]} els @param {string} indent @returns {string} */
function markup(els, indent) {
	return els
		.map((e) => {
			const on = Object.entries(e.on).map(([t, eff]) => {
				const log = `console.log('${label(e.n, t)}')`;
				return eff === '' ? ` on${t}={() => ${log}}` : ` on${t}={(e) => { ${log}; e.${eff === 'stop' ? 'stopPropagation' : 'stopImmediatePropagation'}(); }}`;
			});
			const open = `${indent}<${e.tag} data-n="${e.n}"${on.join('')}${e.spread ? ' {...rest}' : ''}>`;
			return e.kids.length ? `${open}\n${markup(e.kids, indent + '\t')}${indent}</${e.tag}>\n` : `${open}${e.n}</${e.tag}>\n`;
		})
		.join('');
}
/** @param {El[]} els */
function spreadScript(els) {
	const e = flat(els).find((e) => e.spread);
	return e ? `\tlet rest = $state.raw({});\n\texport function spread() {\n\t\trest = { on${e.spread}: () => console.log('${label(e.n, /** @type {string} */ (e.spread))}') };\n\t}\n` : '';
}

/** @param {Case} c @returns {Map<string, string>} */
function program(c) {
	/** @type {Map<string, string>} */
	const files = new Map();
	const inner = Object.keys(c.apps).filter((a) => a !== 'Main');
	const uses = (/** @type {string} */ k) => c.steps.some((s) => s[0] === k);
	let script = '';
	const mounts = uses('mount');
	if (mounts) script += "\timport { mount, unmount } from 'svelte';\n";
	if (uses('on')) script += "\timport { on } from 'svelte/events';\n";
	for (const a of inner) if (!c.late?.includes(a)) script += `\timport ${a} from './${a}.svelte';\n`;
	if (inner.length) {
		const load = inner.map((a) => (c.late?.includes(a) ? `${a}: async () => (await import('./${a}.svelte')).default` : `${a}: () => ${a}`));
		script += `\n\tconst components = { ${load.join(', ')} };\n`;
		if (mounts) script += '\texport async function mountInto(name, target, anchor) {\n\t\tconst app = mount(await components[name](), { target, anchor });\n\t\treturn { app, off: () => unmount(app) };\n\t}\n';
		if (uses('render')) script += '\n\tlet Shown = $state.raw(null);\n\texport async function show(name) {\n\t\tShown = await components[name]();\n\t}\n';
	}
	if (uses('on')) script += `\texport const listen = (node, type, fn, options) => on(node, type, fn, options);\n`;
	script += spreadScript(c.apps.Main);
	files.set('main.svelte', `${script ? `<script>\n${script}</script>\n\n` : ''}${markup(c.apps.Main, '')}${uses('render') ? '{#if Shown}\n\t<Shown />\n{/if}\n' : ''}`);
	for (const a of inner) {
		const s = spreadScript(c.apps[a]);
		files.set(`${a}.svelte`, `${s ? `<script>\n${s}</script>\n\n` : ''}${markup(c.apps[a], '')}`);
	}
	return files;
}

/** @param {Case} c @param {string[][]} logs */
function testBody(c, logs) {
	const q = JSON.stringify;
	/** @type {string[]} */
	const lines = [];
	let fired = 0;
	/** @type {Set<number>} */
	const events = new Set();
	const node = (/** @type {string} */ n) => `nodes[${q(n)}]`;
	const spreadApp = (/** @type {string} */ n) => /** @type {string} */ (Object.keys(c.apps).find((a) => flat(c.apps[a]).some((e) => e.n === n)));
	for (const s of c.steps) {
		switch (s[0]) {
			case 'mount':
				if (s[2] === 'document') {
					lines.push("const anchor = document.body.appendChild(document.createTextNode(''));", 'cleanup.push(() => anchor.remove());', `apps.${s[1]} = await instance.mountInto('${s[1]}', document, anchor);`, 'find(document.body);');
				} else lines.push(`apps.${s[1]} = await instance.mountInto('${s[1]}', ${node(s[2])});`, `find(${node(s[2])});`);
				break;
			case 'render':
				lines.push(`await instance.show('${s[1]}');`, 'flushSync();', 'find(target);');
				break;
			case 'unmount':
				lines.push(`apps.${s[1]}.off();`, `delete apps.${s[1]};`);
				break;
			case 'shadow':
				lines.push(`${node(s[2])} = ${node(s[1])}.attachShadow({ mode: '${s[3]}' });`);
				break;
			case 'div':
				lines.push(`${node(s[1])} = ${node(s[2])}.appendChild(document.createElement('div'));`, `cleanup.push(() => ${node(s[1])}.remove());`);
				break;
			case 'move':
				lines.push(`${node(s[2])}.appendChild(${node(s[1])});`, `cleanup.push(() => ${node(s[1])}.remove());`);
				break;
			case 'disable':
				lines.push(`${node(s[1])}.disabled = true;`);
				break;
			case 'listen':
			case 'on': {
				const [kind, n, type, name, o] = s;
				const eff = o?.eff ? ` e.${o.eff === 'stop' ? 'stopPropagation' : 'stopImmediatePropagation'}();` : '';
				const fn = eff ? `(e) => { console.log(${q(name)});${eff} }` : `() => console.log(${q(name)})`;
				const opts = o?.capture ? ', { capture: true }' : '';
				lines.push(kind === 'on' ? `cleanup.push(instance.listen(${node(n)}, '${type}', ${fn}${opts}));` : `listen(${node(n)}, '${type}', ${fn}${opts});`);
				break;
			}
			case 'spread': {
				const a = spreadApp(s[1]);
				lines.push(`${a === 'Main' ? 'instance' : `apps.${a}.app`}.spread();`, 'flushSync();');
				break;
			}
			case 'fire': {
				const [, ev, n, type, o] = s;
				if (!events.has(ev)) {
					lines.push(`const event${ev} = new window.Event('${type}', { bubbles: ${o?.bubbles ?? true}, composed: ${!!o?.composed} });`);
					events.add(ev);
				}
				lines.push(`${node(n)}.dispatchEvent(event${ev});`, `assert.deepEqual(logs.splice(0), ${q(logs[fired])}, 'dispatch ${++fired}');`);
			}
		}
	}
	const has = (/** @type {string} */ t) => lines.some((l) => l.includes(t));
	const native = has('listen(nodes') && c.steps.some((s) => s[0] === 'listen');
	const body = [
		'/** @type {Record<string, any>} */',
		'const nodes = { document, window, body: document.body, target };',
		"const find = (root) => root.querySelectorAll('[data-n]').forEach((el) => (nodes[el.getAttribute('data-n')] = el));",
		...(has('apps.') ? ['/** @type {Record<string, any>} */', 'const apps = {};'] : []),
		'/** @type {(() => void)[]} */',
		'const cleanup = [];',
		...(native
			? ['const listen = (node, type, fn, options) => {', '\tnode.addEventListener(type, fn, options);', '\tcleanup.push(() => node.removeEventListener(type, fn, options));', '};']
			: []),
		'flushSync();',
		'find(target);',
		'try {',
		...lines.map((l) => '\t' + l),
		'} finally {',
		...(has('apps.') ? ['\tfor (const a of Object.values(apps)) a.off();'] : []),
		'\tfor (const fn of cleanup) fn();',
		'}'
	];
	const args = ['target', 'assert', 'logs', 'window', 'document', 'flushSync', ...(has('instance.') ? ['instance'] : [])];
	return `\t${has('await ') ? 'async ' : ''}test({ ${args.join(', ')} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}\n`;
}

// ---- what is not generated ---------------------------------------------------------------------
/** Checks the restrictions named at the top of this file. @param {Case} c */
function admissible(c) {
	const els = new Map(Object.values(c.apps).flatMap(flat).map((e) => [e.n, e]));
	for (const s of c.steps)
		if (s[0] === 'shadow' && s[3] === 'closed' && Object.keys(els.get(s[1])?.on ?? {}).length) throw new Error(`${c.name}: the closed host ${s[1]} has a handler`);
	if (c.steps.filter((s) => s[0] === 'mount').length > 1 && c.steps.some((s) => s[0] === 'mount' && s[2] === 'document')) throw new Error(`${c.name}: a component may be inside one mounted into the document`);
	const count = new Map();
	for (const s of c.steps) if (s[0] === 'fire') count.set(s[1], (count.get(s[1]) ?? 0) + 1);
	const inShadow = new Set(c.steps.flatMap((s) => (s[0] === 'shadow' ? [s[2]] : [])));
	for (const s of c.steps) {
		if (s[0] !== 'fire' || count.get(s[1]) === 1) continue;
		if (inShadow.size && !s[4]?.composed) throw new Error(`${c.name}: event ${s[1]} may not reach the document`);
		if (s[4]?.bubbles === false) throw new Error(`${c.name}: event ${s[1]} does not bubble`);
		const stop = [...els.values()].some((e) => Object.values(e.on).some((x) => x)) || c.steps.some((t) => (t[0] === 'listen' || t[0] === 'on') && t[4]?.eff);
		if (stop) throw new Error(`${c.name}: event ${s[1]} may be stopped`);
	}
}

// ---- output ------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
let dispatches = 0;
let calls = 0;
for (const c of cases) {
	admissible(c);
	const steps = toModel(c);
	const out = JSON.parse(execFileSync(BIN, ['event-document'], { input: JSON.stringify({ steps }), encoding: 'utf8' }));
	/** @type {string[][]} */
	const logs = out.logs.map((/** @type {[string, number][]} */ l) => l.map(([n]) => n));
	dispatches += logs.length;
	calls += logs.flat().length;
	const late = !!c.late || Object.values(c.apps).some((a) => flat(a).some((e) => e.spread));
	for (const [f, text] of program(c)) files.set(`${c.name}/${f}`, text);
	const only = c.hydrate === 'only' ? 'hydrate only' : c.hydrate ? 'no server mode' : 'client only';
	const why = late ? `; ${only} and in a process of its own, because registered types stay registered in a process` : `; ${only}: the test mounts components, moves elements or adds listeners`;
	files.set(
		`${c.name}/test.js`,
		'// Generated by tools/lean-packages/12-events-01.js from the Lean model of a document with delegation\n' +
			'// roots (formal/lean/SvelteRender/Pkg12Events01*.lean, Annex D). Do not edit: regenerate.\n' +
			"import { defineTest } from '#harness';\n\n" +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${c.what} (generated from the Lean model${why})`)},\n` +
			`\tkind: 'runtime',\n\tmodes: [${c.hydrate === 'only' ? "'hydrate'" : c.hydrate ? "'client', 'hydrate'" : "'client'"}],\n${late ? '\tisolate: true,\n' : ''}\tcompileOptions: { runes: true },\n\n${testBody(c, logs)}});\n`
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
	console.log(JSON.stringify({ tests: cases.length, dispatches, calls }));
}
