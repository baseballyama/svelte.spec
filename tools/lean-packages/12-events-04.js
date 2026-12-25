#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-12-events-04) for the handler functions of event
 * attributes (chapter 12) from the Lean model of their creation and evaluation
 * (formal/lean/SvelteRender/Pkg12Events04*.lean, `svelte-model event-handlers`).
 *
 * A case is a program: state, deriveds, variables of another module, elements with attributes whose values are
 * expressions, effects and template expressions, and steps (code that runs outside any reaction, a flush). State is
 * written as `$state` variables, or as stores, props, variables in legacy mode, variables after an await (`Form`). The
 * script gives it to the model and prints it as a Svelte component with a test. After every step the test
 * checks what user code logged (and with it what was evaluated, when, and in which order), the number of
 * warnings `event_handler_invalid`, and the exceptions that the host reported.
 *
 * Whether an implementation memoizes a handler expression that contains a call is implementation-defined
 * (Annex E), so every case is run with both choices of the model, and the results must be the same.
 *
 *   node tools/lean-packages/12-events-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-12-events-04';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- expressions ---------------------------------------------------------------------------------
/** An expression: the name of a constructor of `Ex` and its arguments. `func` has its body inline.
 * @typedef {any[]} Ex */
const undef = ['lit', ['undef']];
const nul = ['lit', ['null']];
const bool = (/** @type {boolean} */ b) => ['lit', ['bool', b]];
const num = (/** @type {number} */ n) => ['lit', ['num', n]];
const text = (/** @type {string} */ s) => ['lit', ['str', s]];
const thing = ['lit', ['obj', false]];
const sv = (/** @type {number} */ i) => ['sv', i];
const dv = (/** @type {number} */ i) => ['dv', i];
const cell = (/** @type {number} */ i) => ['cell', i];
const self = ['this'];
const tracking = ['tracking'];
const makeEffect = ['mkEffect'];
const newThing = ['new'];
const arrow = (/** @type {Ex} */ body) => ['func', true, body];
const func = (/** @type {Ex} */ body) => ['func', false, body];
const log = (/** @type {string} */ l, /** @type {Ex} */ e = undef) => ['out', l, e];
const boom = (/** @type {string} */ code) => ['fail', ['lit', ['err', code]]];
const call = (/** @type {Ex} */ f) => ['call', f];
const tagged = (/** @type {Ex} */ f) => ['tagged', f];
const pick = (/** @type {Ex} */ e) => ['pick', e];
const set = (/** @type {number} */ i, /** @type {Ex} */ e) => ['setS', i, e];
const setCell = (/** @type {number} */ i, /** @type {Ex} */ e) => ['setC', i, e];
const incr = (/** @type {number} */ i) => ['incr', i];
/** @param {Ex[]} es @returns {Ex} */
const seq = (...es) => (es.length === 1 ? es[0] : ['seq', es[0], seq(...es.slice(1))]);
const cond = (/** @type {Ex} */ c, /** @type {Ex} */ a, /** @type {Ex} */ b) => ['cond', c, a, b];
const fire = (/** @type {number} */ x, /** @type {string} */ t) => ['fire', x, t];

// ---- cases ---------------------------------------------------------------------------------------
/**
 * An element: `on`: its attributes; a String is a text value. `spread`: a spread attribute with these
 * properties, before the attributes. `dynamic`: a `svelte:element`.
 * @typedef {{ on?: Record<string, Ex | string>, spread?: Record<string, Ex | string>, dynamic?: boolean, kids?: Elm[] }} Elm
 * A step after the component has been mounted: code that runs, a flush, a native listener.
 * @typedef {['run', Ex] | ['flush'] | ['listen', number, string, boolean, string]} Step
 * @typedef {{ name: string, spec: string[], what: string, dev?: boolean, state?: Ex[], deriveds?: Ex[], cells?: number,
 *   pre?: Ex[], els: Elm[], texts?: Ex[], effects?: Ex[], steps: Step[], form?: Form }} Case
 * How the state of the model is written: `$state` variables (default); stores, read as `$s0`; variables of a component in
 * legacy mode; props of a component that has the elements (the derived `cond(s, s, f)` is the prop s with the default f);
 * `$state` variables declared after a top-level `await`.
 * @typedef {'store' | 'legacy' | 'prop' | 'await'} Form
 */
/** @type {Case[]} */
const cases = [];
const run = (/** @type {Ex} */ e) => /** @type {Step} */ (['run', e]);
const click = (/** @type {number} */ x) => run(fire(x, 'click'));
const ping = (/** @type {number} */ x) => run(fire(x, 'ping'));
/** @type {Step} */
const flush = ['flush'];
/** The case in production and in dev mode. @param {Case} c */
const both = (c) => {
	cases.push({ ...c, name: `${c.name}-prod`, dev: false });
	cases.push({ ...c, name: `${c.name}-dev`, dev: true });
};
const FUNCTION = 'event.handler.function';
const LEXICAL = 'event.handler.arrow-lexical';
const REEVALUATED = 'event.handler.reevaluated';
const IMPORTS = 'event.handler.imports';
const MEMOIZED = 'event.handler.memoized';
const NULLISH = 'event.handler.nullish';
const NOT_CALLABLE = 'event.handler.not-callable';
const WARNING = 'event.handler.dev-warning';
const UNTRACKED = 'event.handler.untracked';
const S_NOT_CALLABLE = 'event.spread.not-callable';
const S_EVALUATION = 'event.spread.evaluation';
const S_ELEMENT = 'event.svelte-element';

cases.push({
	name: 'function-this',
	spec: [FUNCTION, LEXICAL],
	what: 'A function expression as the handler expression is called itself, with the element as the this value; an arrow function keeps undefined as its this value, for delegated and other types; the function that another expression gives is called with the element too',
	state: [num(0)],
	els: [
		{ on: { onclick: func(log('function', self)), onping: func(log('ping function', self)), onpingcapture: arrow(log('capture arrow', self)) }, kids: [{ on: { onclick: arrow(log('arrow', self)), onping: arrow(log('ping arrow', self)) } }] },
		{ on: { onclick: cond(sv(0), func(log('second function', self)), func(log('first function', self))), onping: cond(sv(0), func(log('second ping function', self)), func(log('first ping function', self))) } }
	],
	steps: [click(1), ping(1), click(2), ping(2), run(set(0, num(1))), click(1), click(2), ping(2)]
});
cases.push({
	name: 'spread-this-dev',
	dev: true,
	spec: [LEXICAL, S_EVALUATION, S_ELEMENT],
	what: 'In dev mode, an arrow function as a spread event handler keeps undefined as its this value, and a function expression is called with the element',
	els: [
		{ spread: {}, on: { onclick: arrow(log('arrow', self)), onping: func(log('function', self)) } },
		{ dynamic: true, on: { onclick: func(log('function', self)), onping: arrow(log('arrow', self)) } }
	],
	steps: [click(0), ping(0), click(1), ping(1)]
});
both({
	name: 'reevaluated',
	spec: [REEVALUATED],
	what: 'A handler expression without a call is evaluated at each dispatch: a state variable, a derived, a conditional expression, before the state that it reads has been flushed',
	state: [undef, undef, num(1)],
	deriveds: [cond(sv(2), sv(0), sv(1))],
	pre: [set(0, arrow(log('a'))), set(1, arrow(log('b')))],
	els: [
		{ on: { onclick: sv(0) } },
		{ on: { onclick: dv(0), onping: dv(0), onpingcapture: sv(1) } },
		{ on: { onclick: cond(sv(2), dv(0), sv(0)), onping: sv(0) } }
	],
	steps: [click(0), click(1), ping(1), click(2), ping(2), run(set(0, arrow(log('c')))), click(0), click(1), ping(1), click(2), ping(2), run(set(2, num(0))), click(1), ping(1), click(2), flush, click(1), run(set(1, arrow(log('d')))), ping(1), click(1)]
});
/** @type {[Form, string][]} */
const forms = [
	['store', 'a store subscription'],
	['legacy', 'a reassigned variable of a component in legacy mode'],
	['prop', 'a prop (with or without a default value)'],
	['await', 'a variable declared after a top-level await of the instance script']
];
for (const [form, what] of forms)
	both({
		name: `reevaluated-${form}`,
		form,
		spec: [REEVALUATED],
		what: `A handler expression that reads ${what} is evaluated at each dispatch, so that the current value is used`,
		state: [undef, undef],
		deriveds: form === 'prop' ? [cond(sv(1), sv(1), arrow(log('default')))] : [],
		pre: [set(0, arrow(log('a')))],
		els: [{ on: { onclick: sv(0), onping: form === 'prop' ? dv(0) : sv(1), onpingcapture: sv(0) } }, { on: { onclick: cond(sv(1), sv(0), nul), onping: sv(0) } }],
		steps: [click(0), ping(0), click(1), ping(1), run(set(0, arrow(log('b')))), click(0), ping(0), ping(1), run(set(1, arrow(log('c')))), click(1), ping(0), run(set(0, undef)), click(0), click(1), ping(0), run(set(1, undef)), ping(0), flush, run(set(0, arrow(log('d')))), click(0), ping(0)]
	});
both({
	name: 'reevaluated-in-dispatch',
	spec: [REEVALUATED, MEMOIZED],
	what: 'A handler that writes state changes the handlers that the same event calls next: their expressions are evaluated when they are called',
	state: [undef, num(1)],
	pre: [set(0, arrow(log('first')))],
	els: [
		{ on: { onclick: sv(0), onping: log('outer evaluated', sv(0)) }, kids: [{ on: { onclick: arrow(set(0, arrow(log('second')))), onping: arrow(set(0, arrow(log('third')))) } }] }
	],
	steps: [click(0), click(1), click(0), ping(1)]
});
both({
	name: 'imports',
	spec: [IMPORTS],
	what: 'An identifier imported from another module is read at each dispatch, also after the module reassigned it to undefined and to another function',
	cells: 2,
	pre: [setCell(0, arrow(log('first'))), setCell(1, arrow(log('other')))],
	els: [{ on: { onclick: cell(0), onping: cell(0), onpingcapture: cell(1) } }],
	steps: [click(0), ping(0), run(setCell(0, arrow(log('second')))), click(0), ping(0), run(setCell(1, undef)), ping(0), run(setCell(0, nul)), click(0), run(setCell(0, arrow(log('third')))), click(0)]
});
both({
	name: 'memoized',
	spec: [MEMOIZED],
	what: 'A handler expression with a call, a tagged template or a spread element is not evaluated when the element is created; the first dispatch evaluates it, and the first dispatch after a signal that it reads changed uses the new value. A call inside a nested function is not a call of the expression',
	state: [undef, num(1), undef],
	deriveds: [log('derived', sv(1))],
	pre: [set(0, arrow(log('handler'))), set(2, arrow(cond(sv(1), arrow(log('one')), arrow(log('zero')))))],
	els: [
		{ on: { onclick: log('evaluated', sv(0)), onping: cond(log('condition', dv(0)), sv(0), arrow(log('else'))) } },
		{ on: { onclick: tagged(sv(2)), onping: call(sv(2)) } },
		{ on: { onclick: pick(sv(0)), onping: arrow(call(arrow(log('nested')))) } }
	],
	steps: [flush, click(0), ping(0), click(1), ping(1), click(2), ping(2), run(set(0, arrow(log('new handler')))), run(set(1, num(0))), click(0), ping(0), click(1), ping(1), click(2), flush, run(set(1, num(5))), ping(1), ping(0)]
});
both({
	name: 'memoized-throws',
	spec: [MEMOIZED, WARNING],
	what: 'A handler expression with a call that throws: the element is created, the exception is thrown at the dispatch, and the handler is called once the expression returns it',
	state: [num(1)],
	els: [{ on: { onclick: cond(sv(0), boom('evaluation'), arrow(log('handler'))), onping: seq(boom('first'), text('x')) } }],
	steps: [click(0), ping(0), run(set(0, num(0))), click(0)]
});
both({
	name: 'nullish',
	spec: [NULLISH],
	what: 'When the value of the handler expression is undefined or null, nothing is called, without an error and without a warning; the handlers of the ancestors are called',
	state: [undef, nul],
	cells: 1,
	els: [
		{ on: { onclick: arrow(log('parent')), onping: arrow(log('parent ping')) }, kids: [{ on: { onclick: sv(0), onping: sv(1), onpingcapture: cell(0) } }] },
		{ on: { onclick: nul, onping: undef, onpingcapture: cond(sv(0), undef, pick(nul)) } }
	],
	steps: [click(1), ping(1), click(2), ping(2), run(set(0, arrow(log('child')))), run(set(1, arrow(log('child ping')))), click(1), ping(1), run(set(0, nul)), run(set(1, undef)), click(1), ping(1)]
});
both({
	name: 'not-callable',
	spec: [NOT_CALLABLE, WARNING],
	what: 'A value that is neither nullish nor callable throws a TypeError at each dispatch, for delegated types, other types and the capture phase; the other handlers of the event are called',
	state: [text('text'), num(5)],
	cells: 1,
	pre: [setCell(0, text(''))],
	els: [
		{ on: { onclick: arrow(log('parent')), onping: arrow(log('parent ping')), onpingcapture: cond(sv(1), sv(1), arrow(log('capture'))) }, kids: [{ on: { onclick: sv(0), onping: sv(1) } }] },
		{ on: { onclick: thing, onping: bool(false), onpingcapture: cell(0) } },
		{ on: { onclick: pick(sv(0)), onping: newThing, onpingcapture: num(0) } }
	],
	steps: [click(1), ping(1), click(2), ping(2), click(3), ping(3), run(set(0, bool(true))), click(1), run(set(0, arrow(log('child')))), run(set(1, nul)), click(1), ping(1)]
});
both({
	name: 'warning',
	spec: [WARNING, NULLISH],
	what: 'In dev mode the warning event_handler_invalid is emitted at each dispatch when the value is not callable and is not nullish, or the evaluation throws, or the expression has side effects: a call, new, an assignment, an update, a sequence with one; not for a call inside another expression, nor when the value is callable. In production mode it is not emitted',
	state: [num(0), undef, undef],
	pre: [set(1, arrow(log('called')))],
	els: [
		{ on: { onclick: call(sv(1)), onping: newThing } },
		{ on: { onclick: set(2, undef), onping: incr(0) } },
		{ on: { onclick: seq(num(1), set(2, nul)), onping: seq(num(1), undef) } },
		{ on: { onclick: cond(call(sv(1)), nul, undef), onping: tagged(sv(1)) } },
		{ on: { onclick: set(2, arrow(log('assigned'))), onping: log('returned', sv(1)) } },
		{ on: { onclick: boom('evaluation'), onping: cond(sv(0), boom('conditional'), undef) } }
	],
	steps: [click(0), ping(0), ping(0), click(1), click(2), ping(2), click(3), ping(3), click(4), ping(4), click(5), ping(5), ping(1), ping(5)]
});

both({
	name: 'untracked-effect',
	spec: [UNTRACKED],
	what: 'A handler of an event that an effect dispatches runs without an active reaction and without an active effect, and they are restored, also when the handler or its expression throws: the effect depends on what it reads itself, before and after the dispatch, and not on what the handlers and their expressions read',
	state: [num(1), num(1), num(1), num(1), undef, num(0)],
	pre: [set(4, arrow(log('state handler', sv(0))))],
	els: [
		{ on: { onclick: arrow(seq(log('handler', sv(0)), log('tracking', tracking), makeEffect)), onping: sv(4), onpingcapture: cond(sv(3), arrow(log('capture', sv(3))), boom('expression')) } }
	],
	effects: [seq(log('before', sv(1)), cond(sv(5), seq(fire(0, 'click'), fire(0, 'ping')), undef), log('tracking in the effect', tracking), makeEffect, log('after', sv(2)))],
	steps: [run(set(5, num(1))), flush, run(set(0, num(2))), flush, run(set(3, num(0))), flush, run(set(4, arrow(log('replaced')))), flush, run(set(1, num(2))), flush, run(set(2, num(2))), flush]
});
both({
	name: 'untracked-derived',
	spec: [UNTRACKED],
	what: 'A handler of an event that a derived or a template expression dispatches runs without an active reaction: it can write state, and what it reads is no dependency of the derived and of the template expression',
	state: [num(1), num(0), num(0), num(0)],
	deriveds: [seq(log('derived', sv(1)), cond(sv(1), fire(0, 'click'), undef), sv(2))],
	els: [
		{ on: { onclick: arrow(seq(log('handler', sv(0)), incr(3))), onping: arrow(seq(log('ping handler', sv(0)), log('tracking', tracking))) } },
		{ on: { onclick: arrow(log('value', dv(0))) } }
	],
	texts: [cond(log('template', sv(2)), fire(0, 'ping'), undef)],
	steps: [click(1), run(set(1, num(1))), click(1), run(set(0, num(2))), click(1), flush, run(set(2, num(1))), flush, click(1), run(set(0, num(3))), flush, run(log('writes', sv(3)))]
});
both({
	name: 'untracked-nested',
	spec: [UNTRACKED],
	what: 'A handler that dispatches another event, inside an effect: both run without an active reaction, and a derived that they read tracks its own reads',
	state: [num(1), num(1), num(0)],
	deriveds: [log('derived', sv(0))],
	els: [{ on: { onclick: arrow(seq(log('outer', dv(0)), fire(1, 'ping'), log('tracking', tracking))) } }, { on: { onping: arrow(seq(log('inner', dv(0)), log('tracking', tracking), boom('inner'))) } }],
	effects: [seq(cond(sv(2), fire(0, 'click'), undef), log('effect', sv(1)))],
	steps: [run(set(2, num(1))), flush, run(set(0, num(2))), flush, run(set(1, num(2))), flush]
});

const spreadBad = (/** @type {boolean} */ dynamic) => ({
	...(dynamic ? { dynamic } : { spread: {} }),
	on: { onclick: sv(0), onping: sv(1), onpingcapture: sv(0) }
});
both({
	name: 'spread-not-callable',
	spec: [S_NOT_CALLABLE, S_ELEMENT],
	what: 'A spread event handler that is neither nullish nor callable throws a TypeError from the listener, delegated or not; the handlers of the ancestors are called, and a function that replaces it is called',
	state: [text('text'), num(5)],
	els: [{ on: { onclick: arrow(log('parent')), onping: arrow(log('parent ping')) }, kids: [spreadBad(false), spreadBad(true)] }, { spread: { onclick: bool(true), onping: thing, onpingcapture: nul } }],
	steps: [click(1), ping(1), click(2), ping(2), click(3), ping(3), run(set(0, arrow(log('child')))), run(set(1, arrow(log('child ping')))), flush, click(1), ping(1), click(2), ping(2)]
});
for (const dynamic of [false, true])
	both({
		name: dynamic ? 'svelte-element-evaluation' : 'spread-evaluation',
		spec: dynamic ? [S_ELEMENT, S_EVALUATION] : [S_EVALUATION],
		what: `The handler expressions of ${dynamic ? 'a svelte:element' : 'an element with a spread attribute'} are evaluated when the element is created and in the flush after a signal that they read changed, not at a dispatch: until the flush the handler is the old one`,
		state: [undef, num(1)],
		deriveds: [cond(sv(1), sv(0), arrow(log('other')))],
		pre: [set(0, arrow(log('first')))],
		els: [
			{ ...(dynamic ? { dynamic } : { spread: { title: 'x' } }), on: { onclick: log('click evaluated', sv(0)), onpingcapture: sv(0) } },
			{ ...(dynamic ? { dynamic } : { spread: {} }), on: { onping: log('ping evaluated', dv(0)) } }
		],
		steps: [click(0), click(0), ping(0), ping(1), run(set(0, arrow(log('second')))), click(0), ping(0), ping(1), flush, click(0), ping(0), ping(1), run(set(1, num(0))), ping(1), flush, ping(1), run(set(0, nul)), flush, click(0), ping(0), ping(1), run(set(0, arrow(log('third')))), run(set(1, num(1))), flush, click(0), ping(0), ping(1)]
	});
cases.push({
	name: 'svelte-element-kinds',
	spec: [S_ELEMENT],
	what: 'The handlers of a svelte:element for delegated types run after the native listeners of its ancestors, the others with the listeners of the element; the attribute named on handles events whose type is the empty String and is not set as an attribute',
	state: [arrow(undef)],
	pre: [set(0, arrow(log('state handler')))],
	els: [{ kids: [{ dynamic: true, on: { id: 'y', on: sv(0), onclick: arrow(log('click')), onclickcapture: arrow(log('click capture')), onping: arrow(log('ping')), oncapture: arrow(log('empty capture')) } }] }, { dynamic: true, on: { on: 'text' } }],
	steps: [['listen', 0, 'click', false, 'parent click'], ['listen', 1, 'click', false, 'click'], ['listen', 0, 'ping', false, 'parent ping'], ['listen', 0, '', false, 'parent empty'], click(1), ping(1), run(fire(1, '')), run(fire(2, '')), run(set(0, undef)), flush, run(fire(1, ''))]
});

// ---- random programs -----------------------------------------------------------------------------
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
/** @type {Case[]} */
const random = [];
for (let seed = 1; seed <= 80; seed++) {
	const r = rng(seed * 7919);
	const pickOne = (/** @type {any[]} */ xs) => xs[Math.floor(r() * xs.length)];
	let labels = 0;
	const label = () => `v${++labels}`;
	// state 0 and 1 hold handlers, state 2 and 3 numbers; a handler reads and writes state
	const body = () => pickOne([() => log(label()), () => log(label(), sv(2)), () => seq(log(label()), incr(3)), () => seq(log(label()), set(2, num(Math.floor(r() * 3)))), () => log(label(), tracking), () => log(label(), dv(1))])();
	const value = () => pickOne([() => arrow(body()), () => arrow(body()), () => arrow(body()), () => func(body()), () => undef, () => nul, () => text('text'), () => num(7)])();
	/** @returns {Ex} */
	const plain = () => pickOne([() => sv(0), () => sv(1), () => dv(0), () => cond(sv(2), sv(0), sv(1)), () => cell(0), () => cond(sv(3), dv(0), nul), value])();
	/** @returns {Ex} */
	const handler = (/** @type {boolean} */ calls) => (calls && r() < 0.4 ? pickOne([() => log(label(), plain()), () => pick(plain()), () => cond(log(label(), sv(2)), plain(), plain())])() : plain());
	/** @param {number} depth @returns {Elm} */
	const elm = (depth) => {
		/** @type {Record<string, Ex>} */
		const on = {};
		const kind = r();
		for (const n of ['onclick', 'onping', 'onpingcapture']) if (r() < 0.75) on[n] = handler(true);
		return { on, ...(kind < 0.2 ? { spread: {} } : kind < 0.4 ? { dynamic: true } : {}), kids: depth && r() < 0.7 ? [elm(depth - 1)] : [] };
	};
	const els = [elm(2), elm(1)];
	const count = (/** @type {Elm[]} */ es) => es.reduce((n, e) => n + 1 + count(e.kids ?? []), 0);
	const total = count(els);
	/** @type {Step[]} */
	const steps = [];
	for (let i = 0; i < 8; i++) {
		steps.push(run(set(0, value())), run(set(1, value())), run(set(2, num(10 + i))));
		if (r() < 0.3) steps.push(run(setCell(0, value())));
		if (r() < 0.5) steps.push(flush);
		steps.push(run(fire(Math.floor(r() * total), pickOne(['click', 'ping']))));
	}
	random.push({
		name: '',
		dev: seed % 2 === 0,
		spec: [REEVALUATED, MEMOIZED, IMPORTS, NULLISH, NOT_CALLABLE, WARNING, S_EVALUATION, S_NOT_CALLABLE],
		what: `Random program (seed ${seed})`,
		state: [undef, undef, num(1), num(0)],
		deriveds: [cond(sv(3), sv(0), sv(1)), log('d1', sv(3))],
		cells: 1,
		pre: [set(0, value()), set(1, value()), setCell(0, value())],
		els,
		steps
	});
}

// ---- the program for the model -------------------------------------------------------------------
/** @param {Elm[]} els @param {number | null} parent @param {{ n: number }} next @returns {{ e: Elm, id: number, parent: number | null }[]} */
const flat = (els, parent, next) =>
	els.flatMap((e) => {
		const id = next.n++;
		return [{ e, id, parent }, ...flat(e.kids ?? [], id, next)];
	});

/** @param {Case} c @param {boolean} memo */
function toModel(c, memo) {
	/** @type {any[]} */
	const bodies = [];
	/** @param {any} e @returns {any} */
	const ex = (e) => {
		if (!Array.isArray(e) || e[0] === 'lit') return e;
		if (e[0] === 'func') {
			const b = ex(e[2]);
			return ['func', e[1], bodies.push(b) - 1];
		}
		return e.map(ex);
	};
	const attr = (/** @type {Ex | string} */ v) => (typeof v === 'string' ? ['text', ['str', v]] : ['ex', ex(v)]);
	const ops = [
		...(c.pre ?? []).map((e) => ['run', ex(e)]),
		...flat(c.els, null, { n: 0 }).map(({ e, parent }) => [
			'create',
			!!e.dynamic,
			parent,
			[...(e.spread ? [['spread', Object.entries(e.spread).map(([k, v]) => [k, attr(v)])]] : []), ...Object.entries(e.on ?? {}).map(([k, v]) => ['attr', k, attr(v)])]
		]),
		...(c.texts ?? []).map((e) => ['text', ex(e)]),
		...(c.effects ?? []).map((e) => ['effect', ex(e)]),
		['flush']
	];
	const setup = ops.length;
	ops.push(...c.steps.map((s) => (s[0] === 'run' ? ['run', ex(s[1])] : s)));
	const state = (c.state ?? []).map((e) => (e[0] === 'lit' ? e[1] : ['undef']));
	const deriveds = (c.deriveds ?? []).map(ex);
	return { setup, input: { bodies, deriveds, state, variables: Array(c.cells ?? 0).fill(['undef']), dev: !!c.dev, memo, ops } };
}

// ---- the Svelte program --------------------------------------------------------------------------
/** The form of the case that is printed. @type {Form | undefined} */
let form;
/** A state variable. @param {number} i */
const variable = (i) => (form === 'store' ? `$s${i}` : `s${i}`);
const q = (/** @type {any} */ x) => JSON.stringify(x);
const str = (/** @type {string} */ s) => (s.includes("'") ? q(s) : `'${s}'`);
/** @param {Ex} e @returns {string} */
function js(e) {
	switch (e[0]) {
		case 'lit': {
			const [k, v] = e[1];
			return k === 'undef' ? 'undefined' : k === 'null' ? 'null' : k === 'obj' ? 'thing' : k === 'str' ? str(v) : k === 'err' ? `error(${str(v)})` : String(v);
		}
		case 'func':
			return e[1] ? `() => ${e[2][0] === 'seq' ? `(${js(e[2])})` : js(e[2])}` : `function () { return ${js(e[2])}; }`;
		case 'sv':
			return variable(e[1]);
		case 'dv':
			return `d${e[1]}`;
		case 'cell':
			return `c${e[1]}`;
		case 'this':
			return 'this';
		case 'tracking':
			return '$effect.tracking()';
		case 'mkEffect':
			return 'createEffect()';
		case 'out':
			return `log(${str(e[1])}, ${js(e[2])})`;
		case 'fail':
			return `fail(${js(e[1])})`;
		case 'call':
			return e[1][0] === 'func' ? `(${js(e[1])})()` : `${js(e[1])}()`;
		case 'tagged':
			return `${js(e[1])}\`\``;
		case 'pick':
			return `[...[${js(e[1])}]][0]`;
		case 'new':
			return 'new Thing()';
		case 'setS':
			return `(${variable(e[1])} = ${js(e[2])})`;
		case 'setC':
			return `setC${e[1]}(${js(e[2])})`;
		case 'incr':
			return `${variable(e[1])}++`;
		case 'seq': {
			/** @type {string[]} */
			const items = [];
			for (let x = e; ; x = x[2]) {
				if (x[0] !== 'seq') {
					items.push(js(x));
					break;
				}
				items.push(js(x[1]));
			}
			return `(${items.join(', ')})`;
		}
		case 'cond':
			return `(${js(e[1])} ? ${js(e[2])} : ${js(e[3])})`;
		case 'fire':
			return `fire(${e[1]}, ${str(e[2])})`;
	}
	throw new Error(`unknown expression ${e[0]}`);
}
/** An expression without redundant outer parentheses, except those of a sequence. @param {Ex} e */
const top = (e) => (e[0] === 'cond' || e[0] === 'setS' ? js(e).slice(1, -1) : js(e));

/** The files of the components. @param {Case} c @returns {Record<string, string>} */
function program(c) {
	form = c.form;
	const uses = (/** @type {string} */ name) => new RegExp(`\\b${name}\\b`).test(rest);
	const attrs = (/** @type {Record<string, Ex | string>} */ on) => Object.entries(on).map(([k, v]) => (typeof v === 'string' ? ` ${k}="${v}"` : ` ${k}={${top(v)}}`)).join('');
	let n = 0;
	/** @param {Elm[]} els @param {string} indent @returns {string} */
	const markup = (els, indent) =>
		els
			.map((e) => {
				const tag = e.dynamic ? 'svelte:element' : 'div';
				const spread = e.spread ? ` {...{ ${Object.entries(e.spread).map(([k, v]) => `${k}: ${typeof v === 'string' ? str(v) : js(v)}`).join(', ')} }}`.replace('{  }', '{}') : '';
				const open = `${indent}<${tag}${e.dynamic ? ' this="div"' : ''} data-n="${n++}"${spread}${attrs(e.on ?? {})}>`;
				return e.kids?.length ? `${open}\n${markup(e.kids, indent + '\t')}${indent}</${tag}>\n` : `${open}</${tag}>\n`;
			})
			.join('');
	const body = markup(c.els, '') + (c.texts ?? []).map((e) => `{${top(e)}}\n`).join('');
	let script = '';
	if (form === 'await') script += '\texport const steps = {};\n\n\tawait Promise.resolve();\n';
	const [open, close] = form === 'store' ? ['writable(', ')'] : form === 'legacy' ? ['', ''] : ['$state(', ')'];
	(c.state ?? []).forEach((e, i) => (script += `\t${form === 'store' ? 'const' : 'let'} s${i} = ${open}${js(e)}${close};\n`));
	if (form !== 'prop') (c.deriveds ?? []).forEach((e, i) => (script += `\tlet d${i} = $derived(${top(e)});\n`));
	for (const e of c.pre ?? []) script += `\t${top(e)};\n`;
	for (const e of c.effects ?? []) script += `\t$effect(() => {\n${statements(e, '\t\t')}\t});\n`;
	const runs = [...new Set(c.steps.filter((s) => s[0] === 'run').map((s) => js(/** @type {Ex} */ (s[1]))))];
	const [before, after] = form === 'await' ? ['Object.assign(steps, {', '});'] : ['export const steps = {', '};'];
	script += `\n\t${before}\n${runs.map((r) => `\t\t${q(r)}: () => ${r}`).join(',\n')}\n\t${after}\n`;
	const names_of = (/** @type {string} */ text) => ['log', 'fail', 'error', 'fire', 'thing', 'Thing', ...Array.from({ length: c.cells ?? 0 }, (_, i) => [`c${i}`, `setC${i}`]).flat()].filter((name) => new RegExp(`\\b${name}\\b`).test(text));
	if (form === 'prop') {
		const states = (c.state ?? []).map((_, i) => `s${i}`);
		const defaults = (c.deriveds ?? []).map((e, i) => {
			if (e[0] !== 'cond' || e[1][0] !== 'sv' || q(e[1]) !== q(e[2])) throw new Error(`${c.name}: not a default value`);
			return `s${e[1][1]}: d${i} = ${js(e[3])}`;
		});
		const props = `\tlet { ${[...states, ...defaults].join(', ')} } = $props();\n`;
		return {
			'main.svelte': `<script>\n\timport Child from './Child.svelte';\n\timport { ${names_of(script).join(', ')} } from './lib.js';\n\n${script}</script>\n\n<Child ${states.map((s) => `{${s}}`).join(' ')} />\n`,
			'Child.svelte': `<script>\n\timport { ${names_of(props + body).join(', ')} } from './lib.js';\n\n${props}</script>\n\n${body}`
		};
	}
	const rest = script + body;
	if (uses('createEffect')) script = `\tfunction createEffect() {\n\t\t$effect(() => {});\n\t}\n${script}`;
	const store = form === 'store' ? "\timport { writable } from 'svelte/store';\n" : '';
	return { 'main.svelte': `<script>\n${store}\timport { ${names_of(rest).join(', ')} } from './lib.js';\n\n${script}</script>\n\n${body}` };
}
/** An expression as statements. @param {Ex} e @param {string} indent @returns {string} */
const statements = (e, indent) => (e[0] === 'seq' ? statements(e[1], indent) + statements(e[2], indent) : `${indent}${top(e)};\n`);

/** @param {Case} c */
const lib = (c) => `// Generated by tools/lean-packages/12-events-04.js. Do not edit: regenerate.
export class Thing {}
export const thing = new Thing();

export const show = (x) =>
	typeof x === 'function' || (typeof x === 'object' && x !== null) ? (x.dataset ? \`element \${x.dataset.n}\` : x.label ? \`error \${x.label}\` : x instanceof TypeError ? 'error TypeError' : typeof x) : String(x);

/** Logs a value and returns it. */
export function log(label, value) {
	console.log(\`\${label}: \${show(value)}\`);
	return value;
}

export const error = (label) => Object.assign(new Error(label), { label });

export function fail(e) {
	throw e;
}

/** Dispatches a new event on an element. */
export function fire(n, type) {
	document.querySelector(\`[data-n="\${n}"]\`).dispatchEvent(new window.Event(type, { bubbles: true }));
}
${Array.from({ length: c.cells ?? 0 }, (_, i) => `\nexport let c${i};\nexport const setC${i} = (value) => (c${i} = value);\n`).join('')}`;

/** @typedef {{ log: string[], warnings: number, errors: string[] }} Did */
/** @param {Case} c @param {Did[]} steps @param {number} setup @param {[string, string | null][][]} attributes */
function testBody(c, steps, setup, attributes) {
	/** @type {string[]} */
	const lines = [];
	const list = (/** @type {string[]} */ xs) => `[${xs.map(str).join(', ')}]`;
	const errors = (/** @type {string[]} */ xs) => list(xs.map((x) => (x === 'error effect_orphan' || x === 'error derived_references_self' ? 'error of the runtime' : x)).sort());
	const first = steps.slice(0, setup);
	const throws = steps.some((s) => s.errors.length);
	const expected = (/** @type {Did[]} */ ds, /** @type {string} */ what) => {
		const w = ds.reduce((n, d) => n + d.warnings, 0);
		const e = ds.flatMap((d) => d.errors);
		return `did(${str(what)}, ${list(ds.flatMap((d) => d.log))}${w || e.length ? `, ${w}` : ''}${e.length ? `, ${errors(e)}` : ''});`;
	};
	lines.push(expected(first, 'mount'));
	c.steps.forEach((s, i) => {
		if (s[0] === 'run') lines.push(`instance.steps[${q(js(s[1]))}]();`);
		else if (s[0] === 'flush') lines.push('flushSync();');
		else lines.push(`node(${s[1]}).addEventListener('${s[2]}', () => console.log('native ${s[4]}'), ${s[3]});`);
		lines.push(expected([steps[setup + i]], `${i + 1}. ${s[0] === 'run' ? js(s[1]) : s[0]}`));
	});
	if (lines[0] === "did('mount', []);" && !throws) lines[0] = "did('mount', []);";
	attributes.forEach((as, x) => {
		for (const [k, v] of as) lines.push(`assert.equal(node(${x}).getAttribute('${k}'), ${v === null ? 'null' : str(v)}, 'attribute ${k} of element ${x}');`);
	});
	const uses = (/** @type {string} */ x) => lines.some((l) => l.includes(x));
	const head = [
		...(c.form === 'await' ? ['// the instance script goes on after its await', 'await new Promise((r) => setTimeout(r));', 'await tick();'] : []),
		...(uses('node(') ? ["const node = (/** @type {number} */ n) => target.querySelector(`[data-n=\"${n}\"]`);"] : []),
		'let warned = 0;',
		'/** @type {string[]} */',
		'const reported = [];',
		'/** @param {ErrorEvent} e */',
		'const onerror = (e) => {',
		"\treported.push(e.error instanceof TypeError ? 'error TypeError' : `error ${e.error.label ?? 'of the runtime'}`);",
		"\te.error.code = 'event_test_error';",
		'};',
		'/** What user code logged, the number of warnings and the exceptions reported since the last call. */',
		'const did = (/** @type {string} */ what, /** @type {string[]} */ log, warned_now = 0, /** @type {string[]} */ errors = []) => {',
		'\tassert.deepEqual(logs.splice(0), log, what);',
		"\tif (level !== 'language') assert.equal(warnings.length - warned, warned_now, `warnings of ${what}`);",
		'\twarned = warnings.length;',
		'\tassert.deepEqual(reported.splice(0).sort(), errors, `errors of ${what}`);',
		'};',
		"window.addEventListener('error', onerror);",
		'try {',
		...lines.map((l) => '\t' + l),
		'} finally {',
		"\twindow.removeEventListener('error', onerror);",
		'}'
	];
	return `\t${c.form === 'await' ? 'async test({ tick, ' : 'test({ '}target, assert, logs, warnings, window, flushSync, instance, level }) {\n${head.map((l) => `\t\t${l}\n`).join('')}\t}\n`.replace(uses('node(') ? '\0' : 'target, ', '');
}

// ---- output --------------------------------------------------------------------------------------
/** The results of the model with and without a memo. @param {Case} c */
const results = (c) =>
	[true, false].map((memo) => {
		const { setup, input } = toModel(c, memo);
		try {
			return { setup, out: JSON.parse(execFileSync(BIN, ['event-handlers'], { input: q(input), encoding: 'utf8' })) };
		} catch (e) {
			throw new Error(`${c.name}: ${/** @type {any} */ (e).stdout}`);
		}
	});
const same = (/** @type {{ out: any }[]} */ rs) => q(rs[0].out) === q(rs[1].out);

// the first random programs whose behavior does not depend on the memo, and that show enough
const RANDOM = 12;
for (const c of random) {
	const n = cases.filter((d) => d.name.startsWith('random')).length;
	if (n === RANDOM) break;
	const rs = results(c);
	if (!same(rs) || !!c.dev !== (n % 2 === 1) || rs[0].out.steps.flatMap((/** @type {any} */ s) => [...s.log, ...s.errors]).length < 12) continue;
	// a second exception of delegated handlers is reported in a microtask, after the check of the step
	if (rs[0].out.steps.some((/** @type {any} */ s) => s.errors.length > 1)) continue;
	cases.push({ ...c, name: `random-${String(n + 1).padStart(2, '0')}` });
}

/** @type {Map<string, string>} */
const files = new Map();
let total = 0;
for (const c of cases) {
	const outs = results(c);
	if (!same(outs)) throw new Error(`${c.name}: the result depends on whether handler expressions are memoized`);
	const { setup, out } = outs[0];
	total += out.steps.length;
	const throws = out.steps.some((/** @type {Did} */ s) => s.errors.length);
	const warnings = out.steps.reduce((/** @type {number} */ n, /** @type {Did} */ s) => n + s.warnings, 0);
	for (const [f, content] of Object.entries(program(c))) files.set(`${c.name}/${f}`, content);
	files.set(`${c.name}/lib.js`, lib(c));
	files.set(
		`${c.name}/test.js`,
		'// Generated by tools/lean-packages/12-events-04.js from the Lean model of handler functions\n' +
			'// (formal/lean/SvelteRender/Pkg12Events04*.lean, Annex D). Do not edit: regenerate.\n' +
			"import { defineTest } from '#harness';\n\n" +
			`export default defineTest({\n\tspec: ${q(c.spec)},\n` +
			`\tdescription: ${q(`${c.what} (generated from the Lean model; client only: the steps do not depend on how the component was created)`)},\n` +
			`\tkind: 'runtime',\n\tisolate: true, // a legacy component of another test changes a flag of the whole process (sec-annex-f-unsafe-mutation)\n\tmodes: ['client'],\n\tcompileOptions: { runes: ${c.form !== 'legacy'}, dev: ${!!c.dev}${c.form === 'await' ? ', experimental: { async: true }' : ''} },\n` +
			(throws ? "\truntimeError: 'event_test_error',\n" : '') +
			(warnings ? `\truntimeWarnings: Array(${warnings}).fill('event_handler_invalid'),\n` : '') +
			`\n${testBody(c, out.steps, setup, out.attributes)}});\n`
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
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, content);
	}
	console.log(q({ tests: cases.length, steps: total }));
}
