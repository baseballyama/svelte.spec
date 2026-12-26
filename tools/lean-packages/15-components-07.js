#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-15-components-07) for the current component context
 * (chapter 15, sec-currentcomponentcontext): context and lifecycle functions called while components are
 * initialized, directly and through functions of other modules, by reactions that run again, by the content
 * of snippets, after an `await`, in event handlers, and in trees that are mounted at each of these places.
 *
 * A case is a program of the Lean model (`Stmt` of formal/lean/SvelteRender/Pkg15Components07.lean) with a
 * list of events. `svelte-model context-run` gives the result of every labelled call in the order of the
 * execution; this script writes the same program as components. Families:
 *
 * - reaction-*: deriveds and effects that run again (context.in-reaction);
 * - snippet-*: expressions of snippets (context.snippet-content);
 * - async-*: setContext in async mode (context.set.after-init);
 * - lifecycle-*: lifecycle functions in functions of other modules, in event handlers and in runes mode
 *   components (lifecycle.during-init, lifecycle.outside, lifecycle.legacy-only);
 * - mount-*: trees mounted without the `context` option (component.mount.context-parent);
 * - random-*: random programs.
 *
 *   node tools/lean-packages/15-components-07.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-15-components-07';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- programs: the JSON of the model -------------------------------------------------------------

/** A statement in the JSON form of `Stmt`. @typedef {any} S */

let label = 0;
/** A literal: a string or a number. @param {string | number} v */
const lit = (v) => (typeof v === 'number' ? { num: [v, 1] } : { str: v });
/** @param {any} q @returns {S} */
const read = (q) => ({ read: { l: label++, q } });
/** getContext(k) @param {string} k */
const get = (k) => read({ get: { k: lit(k) } });
/** hasContext(k) @param {string} k */
const has = (k) => read({ has: { k: lit(k) } });
/** getAllContexts() */
const all = () => read('all');
/** @param {string} k @param {string | number} v @returns {S} */
const set = (k, v) => ({ set: { l: label++, k: lit(k), v: lit(v) } });
/** @param {'onMount' | 'onDestroy' | 'beforeUpdate' | 'afterUpdate'} h @param {S[]} fn @returns {S} */
const hook = (h, ...fn) => ({ hook: { l: label++, h, fn } });
/** @returns {S} */
const say = () => ({ say: { l: label++ } });
/** @param {number} i @returns {S} */
const state = (i) => ({ state: { i } });
/** @param {number} i @returns {S} */
const inc = (i) => ({ inc: { i } });
/** @param {number} d @param {S[]} fn @returns {S} */
const derived = (d, ...fn) => ({ derived: { d, fn } });
/** @param {number} d @returns {S} */
const use = (d) => ({ use: { d } });
/** @param {'user' | 'pre' | 'text' | 'action' | 'attach'} k @param {S[]} fn @returns {S} */
const effect = (k, ...fn) => ({ effect: { k, fn } });
/** The nodes of a fragment with the expressions last: whether an expression is evaluated before or after the
 * components of its fragment are instantiated is not what these tests are about. @param {S[]} body */
const nodes = (body) => [...body.filter((s) => s.effect?.k !== 'text'), ...body.filter((s) => s.effect?.k === 'text')];
/** {#if s[i] is odd (or even)}...{/if} @param {number} i @param {boolean} odd @param {S[]} body @returns {S} */
const when = (i, odd, ...body) => ({ effect: { k: 'block', fn: [{ guard: { i, odd, body: nodes(body) } }] } });
/** @param {S[]} fn @returns {S} */
const teardown = (...fn) => ({ teardown: { fn } });
/** @param {S[]} fn @returns {S} */
const call = (...fn) => ({ call: { fn } });
/** @param {S[]} fn @returns {S} */
const handler = (...fn) => ({ handler: { fn } });
/** @typedef {{ runes?: boolean, script?: S[], template?: S[] }} C */
/** @param {C} c @param {S[]} children @returns {S} */
const comp = ({ runes = true, script = [], template = [] }, ...children) => ({ comp: { runes, script, template: nodes(template), children: nodes(children) } });
/** @param {C} c @param {Record<string, string | number>} [context] @returns {S} */
const mount = ({ runes = true, script = [], template = [] }, context) => ({
	mount: { opt: context ? Object.entries(context).map(([k, v]) => [lit(k), lit(v)]) : null, runes, script, template: nodes(template) }
});
const text = (/** @type {S[]} */ ...fn) => effect('text', ...fn);
const render = 'render';
const top = 'await';

/** `{ click: n }` clicks the button of handler n; 'resume' waits for the awaited promises. @typedef {{ click: number } | 'resume'} E */
/** @typedef {{ name: string, spec: string[], description: string, main: C, events?: E[], async?: boolean, server?: boolean, client?: boolean, unordered?: boolean }} Case */

/** Reads that tell which context is current. */
const who = () => [get('a'), get('b'), has('c')];
/** A component that sets context and, below, a reader. @param {number} v @param {S[]} script @returns {C} */
const reader = (v, ...script) => ({ script: [set('own', v), all(), ...script], template: [comp({ script: [all()] })] });

/** @type {(() => Case)[]} */
const makers = [
	() => ({
		name: 'reaction-derived',
		spec: ['context.in-reaction'],
		description: 'A derived that calls context functions uses the context of its component whoever reads it: a child with other context, an event handler, an effect of the child, at the first evaluation and after changes',
		main: {
			script: [
				set('a', 1),
				derived(0, state(0), ...who()),
				derived(1, use(0), get('a')),
				derived(2, state(1), call(all())),
				handler(use(2)),
				handler(inc(0)),
				handler(inc(1), use(2), inc(0), use(1))
			],
			template: [comp({ script: [set('a', 2), set('b', 2), use(0), get('a'), effect('user', use(1), get('a'))], template: [text(use(0), get('b'))] })]
		},
		events: [{ click: 0 }, { click: 1 }, { click: 2 }, { click: 0 }]
	}),
	() => ({
		name: 'reaction-effects',
		spec: ['context.in-reaction'],
		description: 'Effects that call context functions use the context of their component when they run first and when they run again in a flush after an event: $effect, a nested $effect, $effect.pre, an expression of the template, an attachment, and once an onMount callback and an action',
		main: {
			script: [set('a', 1), handler(inc(0)), handler(inc(1))],
			template: [
				comp({
					script: [
						set('b', 2),
						effect('user', state(0), ...who(), effect('user', state(1), get('b'))),
						effect('pre', state(0), get('a'), call(has('b'))),
						hook('onMount', state(0), all())
					],
					template: [text(state(0), all()), effect('attach', state(1), all()), effect('action', state(1), get('b')), comp({ script: [set('b', 3), effect('user', state(0), all())] })]
				}),
				comp({ script: [effect('user', state(1), all())] })
			]
		},
		events: [{ click: 0 }, { click: 1 }, { click: 0 }]
	}),
	() => ({
		name: 'reaction-late-ancestor',
		spec: ['context.in-reaction', 'context.set', 'component.mount.context-parent'],
		description: 'Context that a component sets after it has mounted a tree is visible to the effects of the instances of the tree that have not called a context function before',
		main: {
			script: [set('a', 1), mount({ script: [effect('user', get('a'), has('b'))], template: [comp({ script: [set('c', 0)] }), comp({ script: [effect('user', all())] })] }), set('a', 2), set('b', 3)]
		},
		client: true
	}),
	() => ({
		name: 'snippet-server',
		spec: ['context.snippet-content', 'context.in-reaction'],
		description: 'During server rendering the content of a component element, also when it is passed on through two components, reads the context of the component that renders it, and a derived that is read by the component that declares it reads the context of this component',
		main: {
			script: [set('a', 'outer'), set('b', 'outer'), derived(0, ...who()), use(0)],
			template: [
				comp(
					{
						script: [set('a', 'middle'), set('c', 'middle')],
						template: [comp({ script: [set('b', 'renderer'), get('a')], template: [render, text(all())] }, text(get('b')), render)]
					},
					text(...who(), call(all())),
					when(0, false, text(...who()), comp({ script: [set('a', 'content'), all(), derived(1, all()), use(1)] }))
				),
				text(...who())
			]
		},
		server: true
	}),
	() => ({
		name: 'snippet-children',
		spec: ['context.snippet-content', 'context.in-reaction'],
		description: 'getContext in the content of a component element reads the context of the component that renders the content, at first and when the expression is evaluated again; a derived of the outer component that the content reads keeps the context of the outer component',
		main: {
			script: [set('a', 'outer'), set('b', 'outer'), derived(0, state(0), get('a')), handler(inc(0))],
			template: [
				text(state(0), get('a')),
				comp(
					{ script: [set('a', 'renderer'), set('c', 'renderer'), get('b')], template: [text(state(0), get('a')), render] },
					text(state(0), ...who()),
					text(use(0)),
					comp({ script: [...who(), effect('user', state(0), get('a'))] })
				),
				text(state(0), has('c'))
			]
		},
		events: [{ click: 0 }, { click: 0 }]
	}),
	() => ({
		name: 'snippet-forwarded',
		spec: ['context.snippet-content'],
		description: 'A snippet that is passed on through two components reads the context of the component that renders it; so does the content of an if block in the snippet, created and evaluated again later',
		main: {
			script: [set('a', 0), handler(inc(0)), handler(inc(1))],
			template: [
				comp(
					{ script: [set('a', 1), set('b', 1)], template: [comp({ script: [set('b', 2), set('c', 2)], template: [render] }, text(state(1), all()), render)] },
					text(state(1), ...who()),
					when(0, true, text(state(1), all()), comp({ script: [set('a', 3)], template: [text(state(1), all())] }))
				)
			]
		},
		events: [{ click: 1 }, { click: 0 }, { click: 1 }, { click: 0 }]
	}),
	() => ({
		name: 'async-set-after-init',
		spec: ['context.set.after-init', 'context.set', 'context.in-reaction'],
		description: 'In async mode setContext works during the initialization, directly, through a function of another module, and in a component that is created later; it throws set_context_after_init and sets nothing in an effect, a derived, an onMount callback and an expression of the template, also when they run again; in an event handler it throws lifecycle_outside_component',
		main: {
			script: [
				set('a', 1),
				call(set('b', 1)),
				derived(0, state(0), set('a', 2), get('a')),
				use(0),
				effect('user', state(0), set('a', 3), call(set('c', 3)), all()),
				hook('onMount', set('a', 4), all()),
				handler(inc(0)),
				handler(set('a', 5))
			],
			template: [when(0, true, comp({ script: [set('a', 6), all()] })), text(set('a', 7), all())]
		},
		events: [{ click: 0 }, { click: 1 }],
		async: true
	}),
	() => ({
		name: 'async-set-after-await',
		spec: ['context.set.after-init', 'context.set', 'context.get'],
		description: 'After a top-level await of the instance script setContext throws set_context_after_init and sets nothing, directly and through a function of another module, while the functions that read context use the context of the instance; a sibling is not affected',
		main: {
			script: [set('a', 1)],
			template: [
				comp({ script: [set('b', 2), all(), top, set('a', 3), call(set('c', 3)), all(), top, set('b', 4), get('b')] }),
				comp({ script: [set('b', 5), all()] })
			]
		},
		events: ['resume'],
		async: true
	}),
	() => ({
		name: 'async-set-server',
		spec: ['context.set.after-init', 'context.set', 'context.get'],
		description: 'During server rendering in async mode setContext works during the initialization, and after a top-level await of the instance script it throws set_context_after_init and sets nothing, directly and through a function of another module, while the functions that read context use the context of the instance',
		main: {
			script: [set('a', 1)],
			template: [comp({ script: [set('b', 2), call(set('c', 1)), all(), top, set('a', 3), call(set('d', 3)), all(), top, set('b', 4), get('b')] })]
		},
		events: ['resume'],
		async: true,
		server: true
	}),
	() => ({
		name: 'lifecycle-outside',
		spec: ['lifecycle.outside', 'context.outside'],
		description: 'In an event handler the four lifecycle functions throw lifecycle_outside_component and register nothing, directly, through a function of another module, and after a component has been mounted by the handler, whose own calls work; the handlers of a runes and of a legacy component behave alike',
		main: {
			script: [handler(...['onMount', 'onDestroy', 'beforeUpdate', 'afterUpdate'].map((h) => hook(/** @type {any} */ (h), say())), call(hook('onMount', say()), call(hook('afterUpdate', say()))))],
			template: [
				comp({
					runes: false,
					script: [
						set('a', 1),
						handler(
							hook('onMount', say()),
							mount({ script: [hook('onMount', say()), get('a')] }),
							...['onDestroy', 'beforeUpdate', 'afterUpdate'].map((h) => hook(/** @type {any} */ (h), say())),
							get('a')
						)
					]
				})
			]
		},
		events: [{ click: 0 }, { click: 1 }]
	}),
	() => ({
		name: 'lifecycle-legacy-only',
		spec: ['lifecycle.legacy-only', 'lifecycle.during-init'],
		description: 'beforeUpdate and afterUpdate throw lifecycle_legacy_only during the initialization of a runes mode component, through a namespace import and through functions of other modules, and register nothing; they work in a legacy child of it, and throw again in a runes mode child of that',
		main: {
			script: [hook('beforeUpdate', say()), call(hook('afterUpdate', say()), call(hook('beforeUpdate', say()))), hook('onMount', say())],
			template: [
				comp({
					runes: false,
					script: [hook('afterUpdate', say()), hook('beforeUpdate', say()), call(hook('beforeUpdate', say()), hook('onMount', say()))],
					template: [comp({ script: [call(hook('beforeUpdate', say())), hook('afterUpdate', say())] })]
				}),
				comp({ script: [hook('afterUpdate', say()), call(hook('onMount', say()))] })
			]
		}
	}),
	() => ({
		name: 'lifecycle-update-server',
		spec: ['lifecycle.legacy-only', 'lifecycle.onmount.server'],
		description: 'During server rendering beforeUpdate, afterUpdate and onMount do nothing, in runes mode and in legacy mode components: they do not throw, and their callbacks are not called',
		main: {
			script: [hook('beforeUpdate', say()), call(hook('afterUpdate', say())), hook('onMount', say()), get('a')],
			template: [comp({ runes: false, script: [hook('beforeUpdate', say()), call(hook('afterUpdate', say()), hook('onMount', say()))] })]
		},
		server: true
	}),
	() => ({
		name: 'lifecycle-through-modules',
		spec: ['lifecycle.during-init'],
		description: 'onMount and onDestroy called through functions of other modules, at any depth, register for the instance that is being initialized: the callbacks run with its context, in the order of its own calls, and the destruction callbacks run when this instance is destroyed, not when its parent or its sibling is',
		main: {
			script: [set('a', 0), call(hook('onDestroy', say()), hook('onMount', get('a'))), handler(inc(0)), handler(inc(1))],
			template: [
				when(
					1,
					false,
					when(
						0,
						false,
						comp({
							script: [set('a', 1), hook('onMount', get('a'), teardown(say())), call(hook('onDestroy', say()), call(hook('onMount', get('a'), teardown(say()))), hook('onDestroy', say())), effect('user', get('a'))],
							template: [comp({ runes: false, script: [set('a', 2), call(hook('onMount', get('a'), teardown(say())), call(hook('onDestroy', say()))), hook('onMount', get('a'))] })]
						})
					),
					comp({ script: [call(call(hook('onDestroy', say()))), get('a')] })
				)
			]
		},
		events: [{ click: 0 }, { click: 0 }, { click: 1 }]
	}),
	() => ({
		name: 'lifecycle-in-reactions',
		spec: ['lifecycle.during-init', 'context.in-reaction'],
		description: 'onMount and onDestroy called during the initialization of a component by a derived that its script reads, or by an expression of its template, do not throw; the callbacks run with the context of this component, and the destruction callbacks run when it is destroyed; in a legacy component the script calls onMount as well',
		main: {
			script: [set('a', 0), derived(0, hook('onMount', get('a')), call(hook('onDestroy', say()))), use(0), handler(inc(0))],
			template: [
				when(
					0,
					false,
					comp({
						script: [set('a', 1), derived(1, hook('onDestroy', say()), hook('onMount', all(), teardown(say()))), use(1)],
						template: [text(hook('onMount', get('a'), teardown(say())), call(hook('onDestroy', say())))]
					}),
					comp({ runes: false, script: [set('a', 2), hook('onMount', get('a'))], template: [text(call(hook('onMount', get('a'), teardown(say()))), hook('onDestroy', say()))] })
				)
			]
		},
		events: [{ click: 0 }]
	}),
	() => ({
		name: 'mount-initialization',
		spec: ['component.mount.context-parent'],
		description: 'A tree mounted without the context option during the initialization of a component, directly or through a function of another module, sees the context of this component in its root and its descendants; with the option it sees only the entries of the option',
		main: {
			script: [set('a', 0)],
			template: [comp({ script: [set('b', 1), mount(reader(2)), call(mount(reader(3))), mount(reader(4), { z: 9 }), all()] }), comp({ script: [mount(reader(5))] })]
		},
		client: true
	}),
	() => ({
		name: 'mount-reactions',
		spec: ['component.mount.context-parent', 'context.in-reaction'],
		description: 'A tree mounted without the context option in an $effect, an onMount callback, an action or an attachment of a component sees the context of this component in its root and its descendants, also when the effect runs again and in the effects of the tree',
		main: {
			script: [set('a', 0), handler(inc(0))],
			template: [
				comp({
					script: [set('b', 1), effect('user', state(0), mount(reader(2, effect('user', state(1), all())))), hook('onMount', mount(reader(3)))],
					template: [effect('action', mount(reader(4))), effect('attach', mount(reader(5)))]
				}),
				comp({ script: [hook('onMount', mount(reader(6)))] })
			]
		},
		events: [{ click: 0 }]
	}),
	() => ({
		name: 'mount-handler',
		spec: ['component.mount.context-parent', 'context.outside'],
		description: 'A tree mounted without the context option in an event handler inherits no entries, whichever component registered the handler; a tree that the mounted tree mounts while it is initialized sees its context',
		main: {
			script: [set('a', 0)],
			template: [comp({ script: [set('b', 1), handler(mount(reader(2, mount(reader(3)))), all(), mount(reader(4), { z: 9 }))] })]
		},
		events: [{ click: 0 }]
	})
];

// ---- random programs -----------------------------------------------------------------------------

/** @param {number} seed */
function random(seed) {
	let s = seed * 2654435761;
	const next = () => {
		s = (s + 0x6d2b79f5) | 0;
		let t = Math.imul(s ^ (s >>> 15), 1 | s);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	const below = (/** @type {number} */ n) => Math.floor(next() * n);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[below(xs.length)];
	return { below, pick };
}

/** Random components, runes mode and legacy, with effects, deriveds, snippets, helpers and mounts. In async
 * mode setContext is also called in reactions. @param {number} seed @param {boolean} async @returns {C} */
function randomProgram(seed, async) {
	const { below, pick } = random(seed);
	const key = () => pick(['a', 'b', 'c']);
	let value = 0;
	let deriveds = 0;
	const reads = () => pick([() => get(key()), () => has(key()), () => all()])();
	const late = () => (async && below(3) === 0 ? set(key(), ++value) : reads());
	const maybeCall = (/** @type {S} */ s) => (below(3) ? s : call(s));
	/** The body of a reaction. @param {number} depth @returns {S[]} */
	const body = (depth) => [
		...(below(4) ? [state(below(2))] : []),
		maybeCall(late()),
		...(deriveds && below(2) ? [use(below(deriveds))] : []),
		...(depth > 0 && below(4) === 0 ? [mount(component(depth - 1, true))] : [])
	];
	/** @param {number} depth @returns {S[]} */
	const statement = (depth) =>
		pick([
			() => [maybeCall(set(key(), ++value))],
			() => [maybeCall(set(key(), ++value))],
			() => [maybeCall(reads())],
			() => [effect('user', ...body(depth))],
			() => [maybeCall(hook('onMount', ...body(depth), teardown(say())))],
			() => [maybeCall(hook('onDestroy', say()))],
			() => [maybeCall(hook(pick(['beforeUpdate', 'afterUpdate']), say()))],
			() => {
				const d = derived(deriveds, state(below(2)), maybeCall(late()));
				return [d, use(deriveds++)];
			}
		])();
	/** @param {number} depth @returns {S[]} */
	const legacyStatement = () =>
		pick([
			() => [maybeCall(set(key(), ++value))],
			() => [maybeCall(reads())],
			() => [maybeCall(hook('onMount', maybeCall(reads()), teardown(say())))],
			() => [maybeCall(hook('onDestroy', say()))]
		])();
	/** @param {number} depth @param {boolean} content whether the element can have content @returns {S[]} */
	const node = (depth, content) =>
		pick([
			() => [text(...body(0))],
			() => [effect(pick(['action', 'attach']), ...body(depth))],
			() => (depth > 0 ? [comp(component(depth - 1, false), ...(below(2) ? [text(...body(0))] : []))] : []),
			() => (depth > 0 ? [comp(component(depth - 1, false), ...node(depth - 1, true))] : []),
			() => (content ? [render] : [text(...body(0))])
		])();
	/** @param {number} depth @param {boolean} root @returns {C} */
	const component = (depth, root) => {
		if (!root && below(4) === 0) {
			return { runes: false, script: Array.from({ length: 1 + below(3) }, () => legacyStatement()).flat(), template: depth > 0 ? [comp(component(depth - 1, false))] : [] };
		}
		const script = Array.from({ length: 1 + below(3) }, () => statement(depth)).flat();
		// context that a parent sets after the creation of a child is implementation-defined: the calls that set come first
		const isSet = (/** @type {S} */ s) => !!s.set || !!s.call?.fn.some(isSet);
		return { script: [...script.filter(isSet), ...script.filter((s) => !isSet(s))], template: [...node(depth, !root), ...(root ? [] : [render]), ...node(depth, false)] };
	};
	const main = component(3, true);
	return { ...main, script: [handler(inc(0)), handler(inc(1)), handler(...reads2()), ...(main.script ?? [])] };
	function reads2() {
		return [reads(), hook(pick(['onMount', 'onDestroy', 'beforeUpdate', 'afterUpdate']), say()), mount({ script: [set('b', ++value), all()] })];
	}
}

const EVERY = ['context.in-reaction', 'context.snippet-content', 'lifecycle.during-init', 'lifecycle.outside', 'lifecycle.legacy-only', 'component.mount.context-parent'];
for (let i = 0; i < 8; i++) {
	const async = i % 4 === 3;
	makers.push(() => ({
		name: `random-${i}`,
		spec: async ? [...EVERY, 'context.set.after-init'] : EVERY,
		description: `A random tree of components with reactions, snippets, functions of other modules and mount calls${async ? ', in async mode' : ''}; the results of a step are compared without their order, which between mounted trees is not specified`,
		unordered: true,
		main: randomProgram(100 + i, async),
		events: [{ click: 0 }, { click: 1 }, { click: 2 }, { click: 0 }],
		async
	}));
}

const cases = makers.map((make) => {
	label = 0;
	return make();
});

// ---- the model -----------------------------------------------------------------------------------

const inputs = cases.flatMap((t) => {
	const { runes = true, script = [], template = [] } = t.main;
	const events = [{ run: { fn: [t.server ? comp(t.main) : { mount: { opt: null, runes, script, template: nodes(template) } }] } }, ...(t.events ?? []).map((e) => (e === 'resume' ? e : { click: { h: e.click } }))];
	const flat = (/** @type {any[]} */ es) => es.flatMap((e) => (e === 'resume' ? [e, e, e] : [e]));
	// the results of a server render are compared at its end
	if (t.server) return [{ server: true, async: !!t.async, events: flat(events) }];
	return events.map((_, i) => ({ server: !!t.server, async: !!t.async, events: flat(events.slice(0, i + 1)) }));
});
/** @type {Array<Array<[number, any]>>} */
const answers = JSON.parse(execFileSync(BIN, ['context-run'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** What `run` logs for a result. @param {any} o @returns {string} */
function show(o) {
	const value = (/** @type {any} */ v) => (typeof v === 'string' ? v : v.num ? String(v.num[0]) : v.str);
	if ('err' in o) return `throws ${o.err}`;
	if ('map' in o) return `{${o.map.map((/** @type {any[]} */ [k, v]) => `${value(k)}: ${value(v)}`).join(', ')}}`;
	return value(o.val);
}

// ---- the files -----------------------------------------------------------------------------------

const HEADER = `Generated by tools/lean-packages/15-components-07.js from the Lean model\n// (formal/lean/SvelteRender/Pkg15Components07*.lean, Annex D). Do not edit: regenerate.\n`;

const RUN = `/** The event handlers that the components register. */
export const handlers = [];
/** Functions that read the deriveds of the program. */
export const deriveds = [];

export function reset() {
	handlers.length = deriveds.length = 0;
}

function show(value) {
	return value instanceof Map ? \`{\${[...value].map(([k, v]) => \`\${k}: \${v}\`).join(', ')}}\` : String(value);
}

/** Logs the number of the call and its result, the entries of a Map, or the code of the error. */
export function run(l, fn) {
	let result;
	try {
		result = show(fn());
	} catch (e) {
		// the format of the message is that of the reference; the test reads the code at the reference level only
		result = \`throws \${/\\w+_\\w+/.exec(e.message)?.[0] ?? e.message}\`;
	}
	console.log([l, result]);
}

export function say(l) {
	console.log([l, 'undefined']);
}

/** For an expression of a template: runs the code and renders nothing. */
export function text(fn) {
	fn();
	return '';
}

/** An action that runs the code. */
export function act(node, fn) {
	fn();
}
`;

const STATE = `/** The states of the program: \`states.now[i]\`. */
export const states = { now: [] };

export function resetState() {
	const now = $state([0, 0]);
	states.now = now;
}

export function inc(i) {
	states.now[i] += 1;
}
`;

/** @type {Map<string, string>} */
const files = new Map();
const literal = (/** @type {any} */ l) => (l.num ? String(l.num[0]) : `'${l.str}'`);
const queryCode = (/** @type {any} */ q) => (q === 'all' ? 'getAllContexts()' : q.get ? `getContext(${literal(q.get.k)})` : `hasContext(${literal(q.has.k)})`);

let answer = 0;
for (const t of cases) {
	const n = t.server ? 1 : 1 + (t.events?.length ?? 0);
	const logs = answers.slice(answer, answer + n);
	answer += n;

	/** Where each labelled call is. @type {Map<number, string>} */
	const places = new Map();
	/** The functions of the other module. @type {string[]} */
	const helpers = [];
	const helperFile = newFile();
	let components = 0;
	let handlers = 0;

	/** The imports of a file. */
	function newFile(runes = true) {
		return { svelte: new Set(), run: new Set(), state: new Set(), helpers: new Set(), components: new Set(), namespace: false, runes, children: false };
	}
	/** @typedef {ReturnType<typeof newFile>} F */

	/** Statements as JavaScript. @param {S[]} body @param {F} f @param {string} where @returns {string[]} */
	function code(body, f, where) {
		return body.flatMap((s) => {
			if (s === 'await') return ['await Promise.resolve();'];
			const [kind, a] = Object.entries(s)[0];
			const fn = (/** @type {string} */ place) => ['() => {', ...code(a.fn, f, `${where}, ${place}`).map((l) => `\t${l}`), '}'];
			const wrap = (/** @type {string} */ before, /** @type {string[]} */ lines, /** @type {string} */ after) =>
				lines.length === 2 ? [`${before}() => {}${after}`] : [before + lines[0], ...lines.slice(1, -1), lines[lines.length - 1] + after];
			switch (kind) {
				case 'read':
				case 'set': {
					const js = kind === 'read' ? queryCode(a.q) : `setContext(${literal(a.k)}, ${literal(a.v)})`;
					f.svelte.add(/^\w+/.exec(js)?.[0]);
					f.run.add('run');
					places.set(a.l, `${where}: ${js}`);
					return [`run(${a.l}, () => ${js});`];
				}
				case 'hook': {
					// importing beforeUpdate or afterUpdate by name in a runes mode component is a compile error
					const named = !f.runes || !/Update/.test(a.h);
					if (named) f.svelte.add(a.h);
					else f.namespace = true;
					f.run.add('run');
					places.set(a.l, `${where}: ${a.h}(...)`);
					return wrap(`run(${a.l}, () => ${named ? '' : 'svelte.'}${a.h}(`, fn(a.h), '));');
				}
				case 'say':
					f.run.add('say');
					places.set(a.l, where);
					return [`say(${a.l});`];
				case 'state':
					f.state.add('states');
					return [`states.now[${a.i}];`];
				case 'inc':
					f.state.add('inc');
					return [`inc(${a.i});`];
				case 'derived':
					f.run.add('deriveds');
					return [`const d${a.d} = $derived.by(() => {`, ...code(a.fn, f, `${where}, derived ${a.d}`).map((l) => `\t${l}`), '\treturn {};', '});', `deriveds[${a.d}] = () => d${a.d};`];
				case 'use':
					f.run.add('deriveds');
					return [`deriveds[${a.d}]?.();`];
				case 'effect':
					return wrap(a.k === 'pre' ? '$effect.pre(' : '$effect(', fn(a.k === 'pre' ? '$effect.pre' : '$effect'), ');');
				case 'teardown':
					return wrap('return ', fn('teardown'), ';');
				case 'call': {
					const name = `f${helpers.length + 1}`;
					const at = helpers.push('') - 1;
					const lines = code(a.fn, helperFile, `${where}, ${name}`);
					helpers[at] = `export function ${name}() {\n${lines.map((l) => `\t${l}\n`).join('')}}\n`;
					if (f !== helperFile) f.helpers.add(name);
					return [`${name}();`];
				}
				case 'handler':
					f.run.add('handlers');
					return wrap(`handlers[${handlers}] = `, fn(`handler ${handlers++}`), ';');
				case 'mount': {
					f.svelte.add('mount');
					const name = component(a);
					f.components.add(name);
					const opt = a.opt ? `, context: new Map([${a.opt.map((/** @type {any[]} */ [k, v]) => `[${literal(k)}, ${literal(v)}]`).join(', ')}])` : '';
					return [`mount(${name}, { target: document.createElement('div')${opt} });`];
				}
			}
			throw new Error(`no code for ${JSON.stringify(s)}`);
		});
	}

	/** Statements as template nodes. @param {S[]} body @param {F} f @param {string} where @returns {string[]} */
	function template(body, f, where) {
		return body.flatMap((s) => {
			if (s === 'render') {
				f.children = true;
				return ['{@render children?.()}'];
			}
			const [kind, a] = Object.entries(s)[0];
			if (kind === 'comp') {
				const name = component(a);
				f.components.add(name);
				const content = template(a.children, f, `${where}, content of ${name}`);
				return content.length ? [`<${name}>`, ...content.map((l) => `\t${l}`), `</${name}>`] : [`<${name} />`];
			}
			if (kind !== 'effect') throw new Error(`no template for ${JSON.stringify(s)}`);
			if (a.k === 'block') {
				const g = a.fn[0].guard;
				f.state.add('states');
				return [`{#if states.now[${g.i}] % 2 === ${g.odd ? 1 : 0}}`, ...template(g.body, f, `${where}, if block`).map((l) => `\t${l}`), '{/if}'];
			}
			const lines = (/** @type {string} */ place) => code(a.fn, f, `${where}, ${place}`).map((l) => `\t${l}`);
			if (a.k === 'text') {
				f.run.add('text');
				return ['{text(() => {', ...lines('expression'), '})}'];
			}
			if (a.k === 'action') f.run.add('act');
			return a.k === 'action' ? ['<i use:act={() => {', ...lines('action'), '}}></i>'] : ['<i {@attach () => {', ...lines('attachment'), '}}></i>'];
		});
	}

	/** Writes a component and returns its name. @param {any} c @param {boolean} [main] @returns {string} */
	function component(c, main = false) {
		const name = main ? 'main' : `C${++components}`;
		const f = newFile(c.runes);
		const script = code(c.script, f, name);
		const markup = template(c.template, f, name);
		if (main) {
			f.run.add('reset');
			f.state.add('resetState');
			script.unshift('reset();', 'resetState();');
			if (handlers) f.run.add('handlers');
			for (let h = 0; h < handlers; h++) markup.push(`<button onclick={() => handlers[${h}]()}>${h}</button>`);
		}
		const props = f.children ? ['let { children } = $props();'] : [];
		files.set(
			`${t.name}/${name}.svelte`,
			`<svelte:options runes={${c.runes}} />\n\n<script>\n${[...imports(f), '', ...props, ...script].map((l) => (l ? `\t${l}\n` : '\n')).join('')}</script>\n${markup.length ? `\n${markup.join('\n')}\n` : ''}`
		);
		return name;
	}

	/** @param {F} f */
	function imports(f) {
		const list = (/** @type {Set<any>} */ names, /** @type {string} */ from) => (names.size ? [`import { ${[...names].sort().join(', ')} } from '${from}';`] : []);
		return [
			...list(f.svelte, 'svelte'),
			...(f.namespace ? [`import * as svelte from 'svelte';`] : []),
			...list(f.run, './run.js'),
			...list(f.state, './state.svelte.js'),
			...list(f.helpers, './helpers.svelte.js'),
			...[...f.components].map((c) => `import ${c} from './${c}.svelte';`)
		];
	}

	component({ runes: true, script: [], ...t.main, template: nodes(t.main.template ?? []) }, true);
	if (helpers.length) files.set(`${t.name}/helpers.svelte.js`, `// ${HEADER}${imports(helperFile).join('\n')}\n\n${helpers.join('\n')}`);
	files.set(`${t.name}/run.js`, `// ${HEADER}\n${RUN}`);
	files.set(`${t.name}/state.svelte.js`, `// ${HEADER}\n${STATE}`);

	/** The results of each event. */
	const parts = logs.map((log, i) => log.slice(i ? logs[i - 1].length : 0));
	if (t.unordered) parts.forEach((p) => p.sort((a, b) => a[0] - b[0] || (show(a[1]) < show(b[1]) ? -1 : 1)));
	const line = (/** @type {[number, any]} */ [l, o]) => `\t\t${JSON.stringify([places.get(l), show(o)])}`;
	const names = [t.server ? 'the rendering' : 'the start', ...(t.events ?? []).map((e) => (e === 'resume' ? 'the awaited promises are settled' : `a click on button ${e.click}`))];
	const used = [...places].filter(([l]) => logs[n - 1].some(([m]) => m === l)).sort((a, b) => a[0] - b[0]);
	const errors = logs[n - 1].some(([, o]) => 'err' in o);
	const steps = (t.events ?? []).map((e, i) =>
		e === 'resume'
			? `\t\tfor (let i = 0; i < 6; i++) await tick();\n\t\tcheck(assert, logs${errors ? ', level' : ''}, ${i + 1});`
			: `\t\tbuttons[${e.click}].click();\n\t\tflushSync();\n\t\tcheck(assert, logs${errors ? ', level' : ''}, ${i + 1});`
	);
	const clicks = (t.events ?? []).some((e) => e !== 'resume');
	const resumes = (t.events ?? []).includes('resume');
	files.set(
		`${t.name}/test.js`,
		`// ${HEADER}import { defineTest } from '#harness';\n\n` +
			`/** The labelled calls of the components. */\nconst places = {\n${used.map(([l, p]) => `\t${l}: ${JSON.stringify(p)}`).join(',\n')}\n};\n\n` +
			`/** What they give in each step, ${t.unordered ? 'sorted by the numbers of the calls' : 'in the order of the execution'}. */\nconst expected = [\n${parts.map((p, i) => `\t// ${names[i]}\n\t[${p.length ? `\n${p.map(line).join(',\n')}\n\t` : ''}]`).join(',\n')}\n];\n\n` +
			`function check(assert, logs${errors ? ', level' : ''}, step) {\n` +
			(errors ? `\t// below the reference level, only that an error is thrown\n\tconst relax = (/** @type {string} */ s) => (level === 'reference' ? s : s.replace(/^throws .*/, 'throws'));\n` : '') +
			`\tconst actual = logs.splice(0)${t.unordered ? '.sort((a, b) => a[0] - b[0] || (a[1] < b[1] ? -1 : 1))' : ''}.map(([l, result]) => [places[l] ?? l, ${errors ? 'relax(result)' : 'result'}]);\n` +
			`\tassert.deepEqual(actual, expected[step]${errors ? '.map(([place, s]) => [place, relax(s)])' : ''});\n}\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(t.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${t.description} (generated from the Lean model${t.server ? '; server only' : t.client ? '; client only: mount is not available on the server' : '; no server mode: the program has effects and events'})`)},\n` +
			`\tkind: 'runtime',\n\tmodes: ${t.server ? `['server']` : t.client ? `['client']` : `['client', 'hydrate']`},\n` +
			(t.async ? `\tcompileOptions: { experimental: { async: true } },\n` : '') +
			(t.server
				? `\n\ttestServer({ assert, logs${errors ? ', level' : ''} }) {\n\t\tcheck(assert, logs${errors ? ', level' : ''}, 0);\n\t}`
				: `\n\t${resumes ? 'async ' : ''}test({ ${clicks ? 'target, flushSync, ' : ''}${resumes ? 'tick, ' : ''}assert, logs${errors ? ', level' : ''} }) {\n` +
					(clicks ? `\t\tconst buttons = target.querySelectorAll('button');\n` : '') +
					[`\t\tcheck(assert, logs${errors ? ', level' : ''}, 0);`, ...steps].join('\n') +
					`\n\t}`) +
			`\n});\n`
	);
}

const names = cases.map((t) => t.name);
if (new Set(names).size !== names.length) throw new Error('two cases have the same name');
if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${NAME}: ${names.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, content);
	}
	console.log(JSON.stringify({ tests: names.length, files: files.size }));
}
