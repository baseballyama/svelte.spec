#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-14) for `<svelte:boundary>` in server rendering and
 * hydration from the Lean model (formal/lean/SvelteSSR/Pkg16SpecialElements14*.lean, `svelte-model
 * pkg-16-special-elements-14`).
 *
 * A server test renders components in the two ways (reading the result, awaiting it), with several `transformError` options, and
 * compares what user code logged and the head and the body, or the exception. A hydration test renders components on the
 * server, changes the output if it says so, hydrates it, and performs operations; after each it compares the log, the exceptions that
 * left the operation and the document, in which `*` marks an element that the server rendered.
 *
 *   node tools/lean-packages/16-special-elements-14.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model. PKG_FUZZ=<first seed>,<count> and PKG_OUT=<directory> write random
 * tests to another directory instead.
 *
 * The input of the command. Variables are numbers; those of a snippet, a component and a script are different everywhere.
 *   Value: a string, null, a boolean, ['undefined'], ['snippet', i], ['promise' | 'thenable', name, how], ['fn', name, throws]
 *   How:   [true, value] (fulfilled), [false, message] (rejected), null (never)
 *   Ex:    ['lit', Value], ['var', n], ['throw', message], ['say', log, Ex], ['show', n] (the name of a value), ['call', n],
 *          ['rec', n, m] (logs the arguments of a failed snippet), ['side', on the server, in the browser]
 *   Node:  ['text', s], ['expr', await, Ex], ['if', await, Ex, Node[], Node[]], ['el', tag, Node[]], ['head', Node[]], ['title', Node[]],
 *          ['comp', [n, Ex][], Node[]], ['boundary', { onerror, failed, pending, x, r }, Node[][], Node[]]
 *   failed, pending: null, ['own', i] (a snippet in the boundary) or ['attr', Ex]; i is a place in the list of snippets
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-16-special-elements-14';
const OUT = process.env.PKG_OUT ?? path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const SERVER = (/** @type {string[]} */ ...names) => names.map((x) => `svelte-boundary.server.${x}`);
const HYDRATE = (/** @type {string[]} */ ...names) => names.map((x) => `svelte-boundary.hydrate.${x}`);

/**
 * @typedef {any} Node
 * @typedef {[string, 'throw' | 'return', any][]} Table
 * @typedef {{ template: Node[], runs: ['sync' | 'async', Table | null][] }} Render
 * @typedef {{ template: Node[], server?: Table | null, client?: Table | null, alter?: ['insert', number], recover?: boolean, ops: any[] }} Hydration
 * @typedef {{ name: string, spec: string[], what: string, async: boolean, renders?: Render[], hydrations?: Hydration[], loose?: boolean }} Case
 */
/** @type {Case[]} */
const cases = [];

// ---- templates ----------------------------------------------------------------------------------

/** @param {string} s @returns {Node} */ const text = (s) => ['text', s];
/** @param {any} x @returns {Node} */ const expr = (x) => ['expr', false, x];
/** @param {any} x @returns {Node} */ const wait = (x) => ['expr', true, x];
/** @param {string} tag @param {...Node} kids @returns {Node} */ const el = (tag, ...kids) => ['el', tag, kids];
/** @param {any} x @param {Node[]} c @param {Node[]} [a] @returns {Node} */ const when = (x, c, a = []) => ['if', false, x, c, a];
/** @param {any} x @param {Node[]} c @param {Node[]} [a] @returns {Node} */ const whenAwait = (x, c, a = []) => ['if', true, x, c, a];
/** @param {...Node} kids @returns {Node} */ const comp = (...kids) => ['comp', [], kids];
/** @param {[number, any][]} script @param {...Node} kids @returns {Node} */ const scripted = (script, ...kids) => ['comp', script, kids];
/** @param {...Node} kids @returns {Node} */ const head = (...kids) => ['head', kids];
/** @param {...Node} kids @returns {Node} */ const title = (...kids) => ['title', kids];
/** @param {any} v */ const lit = (v) => ['lit', v];
/** @param {string} m */ const boom = (m) => ['throw', m];
/** @param {string} s @param {any} x */ const say = (s, x = lit(s)) => ['say', s, x];
/** @param {string} v @param {string} [name] */ const later = (v, name = v) => lit(['promise', name, [true, v]]);
/** @param {string} m @param {string} [name] */ const rejects = (m, name = m) => lit(['promise', name, [false, m]]);
/** @param {string} name @param {string | null} [message] */ const fn = (name, message = null) => lit(['fn', name, message]);

let variables = 0;
/**
 * A boundary with a `failed` snippet of its own, made by a function of its two parameters.
 * @param {(x: number, r: number) => Node[]} failed @param {Node[]} content @param {{ onerror?: any, pending?: any, snippets?: Node[][] }} [more] @returns {Node}
 */
const guard = (failed, content, more = {}) => {
	const [x, r] = [variables++, variables++];
	return ['boundary', { onerror: more.onerror ?? null, failed: ['own', 0], pending: more.pending ?? null, x, r }, [failed(x, r), ...(more.snippets ?? [])], content];
};
/** The same with a snippet that is declared outside, given by an attribute. @param {(x: number, r: number) => Node[]} failed @param {Node[]} content @param {any} [onerror] @returns {Node} */
const guardAttr = (failed, content, onerror = null) => {
	const [x, r] = [variables++, variables++];
	return ['boundary', { onerror, failed: ['attr', lit(['snippet', 0])], pending: null, x, r }, [failed(x, r)], content];
};
/** A boundary with other properties. @param {{ onerror?: any, failed?: any, pending?: any }} p @param {Node[][]} snippets @param {Node[]} content @returns {Node} */
const boundary = (p, snippets, content) => ['boundary', { onerror: p.onerror ?? null, failed: p.failed ?? null, pending: p.pending ?? null, x: variables++, r: variables++ }, snippets, content];
/** A `failed` snippet that shows its arguments. @param {string} n */
const shows = (n) => (/** @type {number} */ x, /** @type {number} */ r) => [el('i', text(`${n} `), expr(['var', x]), text(' '), expr(['call', r]))];
/** One that also logs them. @param {string} n */
const records = (n) => (/** @type {number} */ x, /** @type {number} */ r) => [el('i', text(`${n} `), expr(['show', x]), expr(['rec', x, r]))];

/** `transformError` returns the string `T(e)` for every exception. @type {Table} */
const ON = [];
/** @type {Render['runs']} */
const SYNC = [['sync', ON], ['sync', null]];
/** @type {Render['runs']} */
const ASYNC = [['async', ON], ['async', null]];

// ---- the server ---------------------------------------------------------------------------------

/** @param {string} name @param {string[]} spec @param {string} what @param {boolean} async @param {Render[]} renders */
const server = (name, spec, what, async, renders) => cases.push({ name, spec: SERVER(...spec), what, async, renders });

server('content', ['content'], 'a boundary without a pending property that handles no exception outputs its content, with its head and title, wherever it is; a snippet with another name is not output', true, [
	{
		template: [
			el('p', text('before')),
			boundary({}, [], [el('b', text('one')), expr(lit('two')), boundary({ onerror: fn('h') }, [], [text('nested')])]),
			el('div', guard(shows('no'), [el('b', text('in element')), when(lit(true), [guardAttr(shows('no'), [text('in if')])], [text('no')])])),
			guard(shows('no'), [comp(head(title(text('T')), el('noscript', text('h'))), el('u', text('component')))]),
			boundary({ failed: ['attr', lit(null)] }, [], [text('last')])
		],
		runs: [...SYNC, ...ASYNC]
	},
	{ template: [guard(shows('no'), [el('b', wait(later('one'))), whenAwait(later('x'), [text('two')]), boundary({}, [], [wait(lit('three'))])]), text('end')], runs: ASYNC }
]);

const falsy = [{}, { onerror: fn('h') }, { failed: ['attr', lit(false)], onerror: fn('h') }, { failed: ['attr', lit(null)] }, { failed: ['attr', lit(['undefined'])] }, { failed: ['attr', lit('')] }];
server('no-failed', ['no-failed', 'nested'], 'an exception in the content of a boundary with a falsy failed goes to the nearest boundary around it with a truthy one, through any number of boundaries, whatever onerror is; that one shows its failed snippet in place of its whole content', false,
	[
		(/** @type {string} */ m) => expr(boom(m)),
		(/** @type {string} */ m) => scripted([[variables++, say('script')], [variables++, boom(m)]], text('no')),
		(/** @type {string} */ m) => when(boom(m), [text('no')]),
		(/** @type {string} */ m) => el('b', text('no'), expr(say('reached', boom(m))))
	].map((thrower, i) => ({
		template: [
			guard(shows('outer'), [
				el('b', text('gone')),
				...(i === 0 ? falsy : falsy.slice(0, 2)).map((p, j) => guard(shows(`around${j}`), [text('gone'), boundary(p, [shows('no')(0, 0)], [text('gone'), boundary(falsy[1], [], [el('u', text('gone')), thrower(`e${j}`), expr(say('not evaluated'))])]), text('gone')])),
				boundary({}, [], [text('kept')])
			])
		],
		runs: i === 0 ? [...SYNC, ['async', ON]] : [['sync', ON]]
	}))
);
server('no-failed-render', ['no-failed', 'default-rethrow'], 'without a boundary with a truthy failed around it, or without transformError, the exception leaves render; onerror is not called', true, [
	{ template: [boundary({ onerror: fn('h') }, [], [boundary(falsy[2], [], [text('x'), expr(boom('sync'))])]), text('y')], runs: [...SYNC, ...ASYNC] },
	{ template: [boundary({ onerror: fn('h') }, [], [boundary(falsy[2], [], [text('x'), wait(rejects('async'))])]), text('y')], runs: [...SYNC, ...ASYNC] },
	{ template: [guard(shows('a'), [guardAttr(shows('b'), [guard(shows('c'), [expr(boom('sync'))], { onerror: fn('h') })], fn('h'))])], runs: [['sync', null], ['async', null]] },
	{ template: [guard(shows('a'), [guardAttr(shows('b'), [guard(shows('c'), [whenAwait(later('x'), [expr(boom('late'))])], { onerror: fn('h') })], fn('h'))])], runs: [['async', null]] }
]);
server('nested-await', ['no-failed', 'nested', 'failed'], 'an exception of asynchronous content, and one of content that is created after a wait, goes to the nearest boundary with a truthy failed; an earlier exception in document order, and any that is thrown while the template first runs, comes first', true, [
	{
		template: [
			guard(shows('outer'), [el('b', text('gone')), boundary({ onerror: fn('h') }, [], [text('gone'), wait(rejects('one'))]), wait(later('gone'))]),
			guard(shows('second'), [text('gone'), boundary(falsy[2], [], [whenAwait(later('x'), [text('gone'), guard(shows('in'), [expr(boom('two'))]), expr(boom('three'))])])]),
			guard(shows('third'), [wait(rejects('late')), wait(rejects('later')), expr(boom('first'))]),
			guard(shows('fourth'), [wait(rejects('four')), wait(rejects('five'))])
		],
		runs: ASYNC
	},
	{ template: [guard(shows('invalid'), [text('gone'), boundary({}, [], [el('b', wait(later('x')))])])], runs: SYNC }
]);
server('failed', ['failed'], 'the failed snippet of the boundary, or the one that its attribute names, replaces the content; it gets the value of transformError and a function that does nothing; onerror is not called', true, [
	{
		template: [
			guard(shows('own'), [el('b', text('gone')), expr(boom('a')), text('gone')], { onerror: fn('h') }), el('p', text('between')),
			guardAttr(shows('attribute'), [text('gone'), scripted([[variables++, boom('b')]], text('gone'))], fn('h')),
			el('div', guard((x, r) => [guard((y) => [expr(['var', x]), text('+'), expr(['var', y])], [expr(boom('c'))]), expr(['call', r])], [expr(boom('d'))]))
		],
		runs: [['sync', [['a', 'return', 'value of a']]], ['async', ON]]
	},
	{ template: [guardAttr(shows('attribute'), [text('gone'), wait(rejects('a'))], fn('h')), guard(shows('own'), [wait(later('gone')), wait(rejects('b'))], { onerror: fn('h') })], runs: [['async', [['a', 'return', 'value of a']]]] }
]);
server('failed-head', ['failed-head', 'failed'], 'the head content and the title elements of discarded content are not in the head; those of the failed snippet, and of the rest of the component, are; the title is the last one that is left', true,
	[(/** @type {string} */ m) => expr(boom(m)), (/** @type {string} */ m) => wait(rejects(m))].map((thrower) => ({
		template: [
			comp(head(title(text('first')), el('noscript', text('kept')))),
			guard((x) => [comp(head(el('noscript', text('failed'))), text('shown')), expr(['var', x])], [
				comp(head(title(text('gone')), el('noscript', text('gone'))), text('gone')), boundary({}, [], [comp(head(title(text('gone too'))), el('b', comp(head(el('noscript', text('gone'))))))]), thrower('a')
			]),
			el('div', guard(() => [comp(head(title(text('of failed')))), text('shown')], [comp(head(title(text('gone')))), thrower('b')])),
			guard(shows('no'), [comp(head(el('noscript', text('of content'))), text('content'))]),
			guard(shows('last'), [comp(head(title(text('gone')))), thrower('c')])
		],
		runs: [['async', ON]]
	})));
server('failed-throws', ['failed-throws'], 'an exception of a failed snippet, thrown at once or by an await, or by the call of a failed that is no function, goes to the next boundary around it with a truthy failed, or leaves render; the boundary itself does not handle it', true, [
	{
		template: [
			guard(shows('A'), [boundary({ onerror: fn('h') }, [], [guard((x) => [text('gone'), expr(['var', x]), expr(boom('in snippet'))], [expr(boom('a'))])])]),
			guard(shows('B'), [boundary({ failed: ['attr', lit('junk')] }, [], [expr(boom('b'))])]),
			guard(shows('C'), [guard(() => [guard(() => [expr(boom('third'))], [expr(boom('second'))])], [expr(boom('c'))])])
		],
		runs: [...SYNC, ['async', ON]]
	},
	{
		template: [
			guard(shows('A'), [guard(() => [wait(rejects('late'))], [expr(boom('a'))])]), guard(shows('B'), [guard(() => [expr(boom('now'))], [wait(rejects('b'))])]),
			guard(shows('C'), [guard(() => [wait(rejects('later'))], [wait(rejects('c'))])])
		],
		runs: [['async', ON]]
	},
	...[expr, wait].map((how) => ({ template: [text('x'), guard(() => [how(how === expr ? boom('out') : rejects('out'))], [expr(boom('a'))])], runs: /** @type {Render['runs']} */ ([['async', ON]]) }))
]);
server('transform-throws', ['transform-throws'], 'an exception of transformError, or the reason of a promise that it returned, goes to the next boundary around it, for which transformError is called with it, or leaves render; the failed snippet is not evaluated', true, [
	...[(/** @type {string} */ m) => expr(boom(m)), (/** @type {string} */ m) => wait(rejects(m))].flatMap((thrower) => [
		{
			template: [
				guard(shows('outer'), [boundary({ onerror: fn('h') }, [], [guard(() => [expr(say('not evaluated'))], [text('gone'), thrower('a')])]), text('gone')]),
				guard(shows('A'), [guard(() => [expr(say('not evaluated'))], [guard(() => [expr(say('not evaluated'))], [thrower('b')])])])
			],
			runs: /** @type {Render['runs']} */ ([
				['async', [['a', 'throw', 'from a'], ['b', 'throw', 'from b'], ['from b', 'throw', 'again']]],
				['async', [['a', 'return', ['promise', 'p', [false, 'reason a']]], ['b', 'throw', 'from b']]],
				['async', [['a', 'throw', 'from a'], ['from a', 'throw', 'out']]]
			])
		}
	]),
	{ template: [guard(() => [expr(say('not evaluated'))], [guard(() => [expr(say('not evaluated'))], [expr(boom('a'))])])], runs: [['sync', [['a', 'throw', 'x'], ['x', 'throw', 'out']]], ['async', [['a', 'throw', 'x'], ['x', 'return', ['promise', 'p', [false, 'out']]]]]] }
]);
server('transform-promise', ['transform-promise', 'transform-throws'], 'a Promise that transformError returns is awaited by an awaited render, and is an await_invalid error when the result is read; another thenable is given to the failed snippet as it is, but awaited for an exception of asynchronous content; that error and a rejection go to the next boundary', true, [
	...[(/** @type {string} */ m) => expr(boom(m)), (/** @type {string} */ m) => wait(rejects(m))].map((thrower, i) => ({
		template: [text('x'), guard((x) => [text('failed '), expr(['show', x])], [text('gone'), thrower('a')]), guard((x) => [text('failed '), expr(['show', x])], [guard((x) => [text('inner '), expr(['show', x])], [thrower('b')])])],
		runs: /** @type {Render['runs']} */ ([
			...(i ? [] : ['sync']), 'async'
		].flatMap((mode) => [
			[mode, [['a', 'return', ['thenable', 't', [true, 'unwrapped']]], ['b', 'return', ['promise', 'p', [true, 'awaited']]]]],
			...(mode === 'async' ? [[mode, [['a', 'return', ['promise', 'p', [true, 'awaited']]], ['b', 'return', ['thenable', 't', [false, 'reason']]]]], [mode, [['a', 'return', ['promise', 'p', null]]]]] : [])
		]))
	})),
	{ template: [guard(shows('no'), [expr(boom('a'))])], runs: [['sync', [['a', 'return', ['promise', 'p', [true, 'awaited']]]]]] }
]);
const evaluated = [el('b', expr(say('not evaluated'))), expr(boom('no')), scripted([[variables++, say('not evaluated')]], head(title(text('no'))))];
server('pending', ['pending'], 'outside async mode, a boundary with a pending snippet, its own or one that the attribute names, outputs that snippet; the content is not evaluated', false, [
	{
		template: [
			text('a'), boundary({ pending: ['own', 0], onerror: fn('h') }, [[el('i', text('wait')), expr(say('pending', lit('!')))]], evaluated),
			el('div', boundary({ pending: ['attr', lit(['snippet', 0])] }, [[text('attribute')]], evaluated)), guard(shows('no'), evaluated, { pending: ['own', 1], snippets: [[text('both')]] }),
			boundary({ pending: ['own', 0] }, [[boundary({ pending: ['own', 0] }, [[text('nested')]], evaluated)]], evaluated)
		],
		runs: [...SYNC, ['async', ON]]
	}
]);
server('pending-await', ['pending', 'failed'], 'in async mode the same holds, also for asynchronous content, whether the result is read or awaited; an exception of the pending snippet is handled as one of the content', true, [
	{ template: [boundary({ pending: ['own', 0] }, [[el('i', text('wait'))]], [wait(rejects('no')), wait(later('no')), ...evaluated]), el('div', guard(shows('no'), [wait(rejects('no'))], { pending: ['own', 1], snippets: [[text('both')]] }))], runs: [...SYNC, ...ASYNC] },
	{ template: [boundary({ pending: ['own', 0] }, [[wait(later('awaited'))]], evaluated), guard(shows('failed'), evaluated, { pending: ['own', 1], snippets: [[text('gone'), expr(boom('pending'))]] })], runs: [['async', ON]] }
]);
server('pending-nullish', ['pending-nullish', 'content'], 'with a pending attribute that is null or undefined the content is output', false, [
	{
		template: [scripted([[100, lit(null)], [101, lit(['undefined'])]],
			...[lit(null), lit(['undefined']), ['var', 100], ['var', 101]].map((x) => boundary({ pending: ['attr', x] }, [], [el('b', text('content')), expr(say('evaluated', lit('!')))])),
			guard(shows('failed'), [text('gone'), expr(boom('a'))]), ['boundary', { onerror: null, failed: ['own', 0], pending: ['attr', ['var', 101]], x: 102, r: 103 }, [shows('failed')(102, 103)], [text('gone'), expr(boom('b'))]])],
		runs: [['sync', ON], ['async', ON]]
	}
]);

// ---- hydration ----------------------------------------------------------------------------------

const MICRO = ['micro'];
const FLUSH = ['flush'];
/** @param {string} name @param {string[]} spec @param {string} what @param {boolean} async @param {Hydration[]} hydrations */
const hydration = (name, spec, what, async, hydrations) => cases.push({ name, spec: HYDRATE(...spec), what, async, hydrations });
/** Content that throws on the server only. @param {string} m */
const onServer = (m) => expr(['side', boom(m), say(`content ${m}`)]);
/** Content that throws in the browser only. @param {string} m */
const onClient = (m) => expr(['side', lit('server'), boom(m)]);

const failedTwice = () => [
	el('p', text('p')), guard(records('one'), [el('b', text('content')), onServer('a')], { onerror: fn('h1') }), guard(records('two'), [onServer('b')]),
	boundary({ onerror: fn('no') }, [], [text('fine'), guardAttr(records('three'), [onServer('c')], fn('h3'))]), el('div', guard((x, r) => [...records('four')(x, r), guard(records('inner'), [onServer('d')], { onerror: fn('h5') })], [onServer('e')], { onerror: fn('h4') }))
];
hydration('hydrate-failed-onerror', ['failed-onerror'], 'for each boundary whose failed snippet the server rendered, onerror is called once, in a microtask after hydrate has returned, with the value of transformError on the server and the reset function that the snippet has; the content is not evaluated', false, [
	{ template: failedTwice(), server: ON, client: [['a', 'throw', 'not called']], ops: [MICRO, MICRO, FLUSH] }, { template: failedTwice(), server: ON, ops: [FLUSH, MICRO, FLUSH] }, { template: failedTwice(), server: ON, ops: [['unmount'], MICRO, FLUSH] }
]);
hydration('hydrate-failed-onerror-throws', ['failed-onerror'], 'when the onerror of one boundary throws, the next boundary around it handles the exception, and the ones after it that are destroyed with it get no call; those that were queued before and those outside do', false, [
	{
		template: [
			guard(records('outer'), [
				guard(records('one'), [onServer('a')], { onerror: fn('h1') }), boundary({}, [], [guard(records('two'), [onServer('b')], { onerror: fn('h2', 'x') })]), guard(records('three'), [onServer('c')], { onerror: fn('h3') })
			], { onerror: fn('h') }),
			guard(records('four'), [onServer('d')], { onerror: fn('h4') })
		],
		server: ON, ops: [FLUSH, MICRO]
	}
]);
hydration('hydrate-failed-onerror-pending', ['failed-onerror', 'pending'], 'a boundary in a hydrated pending snippet whose failed snippet the server rendered calls its onerror once, although the content replaces the pending snippet', false, [
	{ template: [boundary({ pending: ['own', 0] }, [[guard(records('one'), [onServer('a')], { onerror: fn('h1') })]], [el('p', expr(say('content')))])], server: ON, ops: [MICRO, FLUSH] },
	{ template: [guard(records('no'), [boundary({ pending: ['own', 0] }, [[guard(records('one'), [onServer('a')], { onerror: fn('h1') })]], [el('p', expr(boom('c')))]), guard(records('two'), [onServer('b')], { onerror: fn('h2') })], { onerror: fn('h') })], server: ON, ops: [FLUSH, MICRO] }
]);
const mismatched = (/** @type {Node[]} */ ...first) => [
	...first, guard(records('no'), [el('div', guard(records('no'), [boundary({ onerror: fn('h') }, [], [el('p', text('inner'))])], { onerror: fn('h') }))], { onerror: fn('h') }), el('p', text('last'))
];
hydration('hydrate-mismatch', ['mismatch'], 'a hydration mismatch in the content of nested boundaries that can handle errors calls no onerror and renders no failed snippet: hydrate mounts the component, or throws hydration_failed when recover is false; an onerror that waited for its microtask is not called either', false, [
	{ template: mismatched(), alter: ['insert', 2], ops: [MICRO, FLUSH] }, { template: mismatched(), alter: ['insert', 2], recover: false, ops: [] },
	{ template: mismatched(guard(records('one'), [el('b', onServer('a'))], { onerror: fn('h1') })), server: ON, alter: ['insert', 3], ops: [MICRO, FLUSH] },
	{ template: [guard(records('no'), [el('div', boundary({}, [], [el('p', text('x'))])), guard(records('yes'), [onClient('new')], { onerror: fn('h') })], { onerror: fn('no') })], alter: ['insert', 2], ops: [FLUSH] }
]);
hydration('hydrate-mismatch-user-exception', ['mismatch'], 'a user exception that is thrown while the content is hydrated is handled by the nearest boundary that can handle errors, as one that is thrown while the content is created: hydrate returns and the rest is hydrated', false, [
	{
		template: [
			el('p', text('p')), guard(records('no'), [el('div', guard(records('one'), [el('b', text('gone')), boundary({}, [], [el('u', onClient('a')), text('gone')])], { onerror: fn('h1') })), boundary({ onerror: fn('h2') }, [], [onClient('b')])], { onerror: fn('no') }),
			el('p', text('last'))
		],
		client: ON, ops: [FLUSH, MICRO]
	}
]);
const sleepy = (/** @type {Node[]} */ ...content) => boundary({ pending: ['own', 0] }, [[el('i', text('wait'))]], content);
hydration('hydrate-pending-sync', ['pending'], 'outside async mode, hydration adopts the pending snippet that the server rendered, and evaluates and shows the content in a microtask or before flushSync() returns', false, [
	...[MICRO, FLUSH].map((op) => ({
		template: [
			el('p', text('p')), sleepy(el('b', expr(say('content')))), el('div', boundary({ pending: ['attr', lit(['snippet', 0])] }, [[el('i', text('attribute'))]], [sleepy(el('u', expr(say('nested'))))])),
			guard(records('failed'), [el('b', text('gone')), expr(boom('a'))], { onerror: fn('h'), pending: ['own', 1], snippets: [[el('i', text('wait'))]] }), guard(records('no'), [text('fine')], { pending: ['own', 1], snippets: [[text('wait')]] }), el('p', text('last'))
		],
		ops: [op, MICRO]
	}))
]);
hydration('hydrate-pending-await', ['pending'], 'in async mode, the hydrated pending snippet stays until the async work of the content has settled; content without such work replaces it at once; a rejection goes to the boundary', true, [
	{
		template: [
			sleepy(el('b', wait(later('one'))), el('u', wait(later('two')))), sleepy(el('b', expr(say('at once')))), sleepy(sleepy(el('b', wait(later('one', 'three')))), el('u', text('inner is pending'))),
			guard(records('failed'), [el('b', wait(rejects('no')))], { onerror: fn('h'), pending: ['own', 1], snippets: [[el('i', text('wait'))]] })
		],
		ops: [MICRO, ['settle', ['one']], MICRO, ['settle', ['two']], MICRO, ['settle', ['no']], MICRO, ['settle', ['three']], MICRO]
	},
	{ template: [sleepy(el('b', wait(later('one')))), sleepy(el('b', expr(say('at once'))))], ops: [FLUSH, ['settle', ['one']], MICRO] }
]);

// ---- random tests -------------------------------------------------------------------------------

/** @param {number} seed */
function random(seed) {
	let s = (seed * 2654435761) >>> 0;
	const int = (/** @type {number} */ n) => {
		s = (s + 0x6d2b79f5) >>> 0;
		let t = Math.imul(s ^ (s >>> 15), 1 | s);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) % n;
	};
	return { int, /** @template T @param {T[]} l @returns {T} */ pick: (l) => l[int(l.length)] };
}

/** @param {number} seed @returns {Case} */
function randomServer(seed) {
	const { int, pick } = random(seed);
	const async = int(4) > 0;
	let names = 0;
	const thrown = /** @type {string[]} */ ([]);
	const message = () => (thrown.push(`e${thrown.length}`), thrown[thrown.length - 1]);
	/** @param {number[]} scope @returns {any} */
	const plain = (scope) => (scope.length && int(3) === 0 ? ['show', pick(scope)] : int(4) === 0 ? say(`l${names++}`) : lit(`s${names++}`));
	/** @param {number[]} scope */
	const awaited = (scope) => pick([() => later(`p${names++}`), () => rejects(message()), () => plain(scope), () => boom(message()), () => lit(['thenable', 't', [true, `u${names++}`]])])();
	/** @param {number} depth @param {number[]} scope @param {number} n @returns {Node[]} */
	const nodes = (depth, scope, n = 1 + int(3)) => Array.from({ length: n }, () => node(depth, scope));
	/** @param {number} depth @param {number[]} scope @returns {Node} */
	const node = (depth, scope) => {
		if (depth === 0 || int(4) === 0)
			return pick([() => text(`t${names++}`), () => expr(plain(scope)), () => expr(plain(scope)), () => expr(boom(message())), () => (async ? wait(awaited(scope)) : expr(boom(message())))])();
		const d = depth - 1;
		return pick([
			() => el(pick(['div', 'section']), ...nodes(d, scope)),
			() => ['if', async && int(2) === 0, int(5) ? lit(pick(['yes', ''])) : boom(message()), nodes(d, scope), nodes(d, scope)],
			() => {
				const v = variables++;
				return ['comp', [[v, int(5) ? plain(scope) : boom(message())]], [...(int(2) ? [head(...(int(2) ? [title(...(int(2) ? [text(`T${names++}`)] : [expr(plain([...scope, v]))]))] : []), el('noscript', text(`h${names++}`)))] : []), ...nodes(d, [...scope, v])]];
			},
			...[1, 2, 3, 4].map(() => () => {
				const [x, r] = [variables++, variables++];
				const failed = pick([null, ['own', 0], ['own', 0], ['own', 0], ['attr', lit(['snippet', 0])], ['attr', lit(false)]]);
				const pending = pick([null, null, null, null, null, null, ['own', 1], ['attr', lit(null)]]);
				return ['boundary', { onerror: int(2) ? fn('h') : null, failed, pending, x, r }, [[...(int(2) ? [expr(['call', r])] : []), ...nodes(d, [...scope, x])], nodes(d, scope)], nodes(d, scope)];
			})
		])();
	};
	const template = [guard((x) => [text('root '), expr(['show', x])], nodes(3, [], 4)), ...nodes(2, [], 2).slice(0, int(3))];
	const table = /** @type {Table} */ (thrown.flatMap((e) => pick([[], [], [[e, 'throw', `x${e}`]], [[e, 'return', ['promise', 'p', [true, `P${e}`]]]], [[e, 'return', ['promise', 'p', [false, `r${e}`]]]], [[e, 'return', ['thenable', 't', [true, `U${e}`]]]]])));
	return { name: `random-${seed}`, spec: SERVER('content', 'failed', 'nested', 'failed-throws', 'transform-throws', 'transform-promise', 'failed-head'), what: 'a random template with boundaries, rendered with and without transformError', async, loose: async, renders: [{ template, runs: [['sync', table], ['async', table], ['async', ON], ['async', null]] }] };
}

/** @param {number} seed @returns {Case} */
function randomHydration(seed) {
	const { int, pick } = random(seed + 7777);
	let names = 0;
	/** @param {number} depth @param {boolean} live whether the server renders this @param {boolean} [throws] whether an onerror may throw @returns {Node[]} */
	const nodes = (depth, live, throws = false) => Array.from({ length: 1 + int(3) }, () => node(depth, live, throws));
	/** @param {number} depth @param {boolean} live @param {boolean} throws @returns {Node} */
	const node = (depth, live, throws) => {
		const k = names++;
		if (depth === 0 || int(4) === 0) return el('b', int(3) ? text(`t${k}`) : expr(say(`l${k}`)));
		const d = depth - 1;
		return pick([
			() => el('div', ...nodes(d, live, throws)),
			() => when(lit(int(2) ? 'x' : ''), nodes(d, live, throws), nodes(d, live, throws)),
			() => sleepy(...nodes(d, false, throws)),
			() => boundary({}, [], nodes(d, live, throws)),
			...[1, 2, 3].map(() => () => {
				const thrower = live ? pick([onServer, onServer, onClient]) : (/** @type {string} */ m) => expr(boom(m));
				const content = [...nodes(d, live, true), ...(int(4) ? [thrower(`e${k}`)] : [])];
				// an exception of an onerror in a failed snippet goes to the boundary of the snippet, which shows it again, and so on
				return guard((x, r) => [...records(`f${k}`)(x, r), ...nodes(d, live)], content, { onerror: int(3) ? fn(`h${k}`, throws && int(4) === 0 ? `x${k}` : null) : null });
			})
		])();
	};
	const template = [guard(records('root'), nodes(3, true, true)), ...nodes(1, true).slice(0, int(2))];
	return {
		name: `random-hydrate-${seed}`, spec: HYDRATE('failed-onerror', 'pending'), what: 'a random template with boundaries', async: int(2) === 0,
		hydrations: [{ template, server: ON, client: ON, ops: [pick([MICRO, FLUSH]), MICRO] }]
	};
}

const fuzz = process.env.PKG_FUZZ?.split(',').map(Number);
if (fuzz) cases.length = 0;
for (const seed of fuzz ? Array.from({ length: fuzz[1] }, (_, i) => fuzz[0] + i) : [1, 2, 3, 4, 5, 6]) cases.push(randomServer(seed));
for (const seed of fuzz ? Array.from({ length: fuzz[1] }, (_, i) => fuzz[0] + i) : [1, 2, 3, 4]) cases.push(randomHydration(seed));

// ---- the model ----------------------------------------------------------------------------------

/** @param {any} input */
const model = (input) => JSON.parse(execFileSync(BIN, ['pkg-16-special-elements-14'], { input: JSON.stringify(input), maxBuffer: 1 << 28, encoding: 'utf8' }));

/** @param {any} x the largest number of snippets of a boundary in it @returns {number} */
const snippets = (x) => (Array.isArray(x) ? Math.max(x[0] === 'boundary' ? x[2].length : 0, ...x.map(snippets)) : 0);
/** Numbers reset functions in the order in which they appear in the logs. @param {string[][]} logs */
const renumber = (logs) => {
	/** @type {string[]} */
	const seen = [];
	return logs.map((l) => l.map((s) => s.replace(/reset (\d+)/g, (_, n) => (seen.includes(n) || seen.push(n), `reset ${seen.indexOf(n)}`))));
};

/** @param {Case} x */
function expected(x) {
	const inputs = x.renders
		? x.renders.flatMap((r) => r.runs.map(([mode, transform]) => ({ template: r.template, transform, mode: x.async ? mode : 'sync' })))
		: (x.hydrations ?? []).map((h) => ({ template: h.template, server: h.server ?? null, client: h.client ?? null, alter: h.alter ?? null, recover: h.recover ?? null, ops: h.ops, snippets: snippets(h.template) }));
	return model(inputs).map((/** @type {any} */ out, /** @type {number} */ i) => {
		if (out.error) throw new Error(`${x.name}: ${out.error}`);
		if (x.renders) return { log: out.log, ...(typeof out.result === 'string' ? { never: true } : out.result) };
		const { server, log, warnings, threw, doc, steps = [] } = out;
		// without the option, nothing can be seen of the function that returns its argument
		const seen = (/** @type {string[]} */ l) => (inputs[i].client ? l : l.filter((s) => !s.startsWith('transform ')));
		const logs = renumber([log, ...steps.map((/** @type {any} */ s) => s.log)].map(seen));
		return { server, start: { log: logs[0], ...(threw ? { threw } : { doc }) }, warnings, steps: steps.map((/** @type {any} */ s, /** @type {number} */ k) => ({ log: logs[k + 1], ...(s.uncaught.length ? { threw: s.uncaught[0] } : {}), doc: s.doc })) };
	});
}

// ---- components ---------------------------------------------------------------------------------

/** @param {any} v */
const str = (v) => (typeof v === 'string' ? `'${v}'` : v === undefined ? 'undefined' : String(v));

/**
 * The files of the component `file` with the template. With `blocks`, an expression that logs is in a block of its own: the order in which a client evaluates
 * the expressions of one fragment and creates its blocks is not what these tests are about.
 * @param {string} file @param {Node[]} template @param {Map<string, string>} out @param {boolean} [blocks]
 */
function component(file, template, out, blocks = false) {
	let parts = 0;
	let ids = 0;
	/** @param {any} v @param {string} snippet @returns {string} */
	const value = (v, snippet) => {
		if (!Array.isArray(v)) return str(v);
		if (v[0] === 'undefined') return 'undefined';
		if (v[0] === 'snippet') return `${snippet}_${v[1]}`;
		if (v[0] === 'fn') return `handler(${v.slice(1).filter((/** @type {any} */ a) => a !== null).map(str).join(', ')})`;
		return `${v[0]}(${str(v[1])}${v[2] ? `, ${v[2].map(str).join(', ')}` : ''})`;
	};
	/** @param {any} x @param {string} [snippet] @returns {string} */
	const js = (x, snippet = '') => {
		switch (x[0]) {
			case 'lit': return value(x[1], snippet);
			case 'var': return `v${x[1]}`;
			case 'throw': return `fail(${str(x[1])})`;
			case 'say': return x[2][0] === 'lit' && x[2][1] === x[1] ? `say(${str(x[1])})` : `say(${str(x[1])}, () => ${js(x[2])})`;
			case 'show': return `name(v${x[1]})`;
			case 'call': return `called(v${x[1]})`;
			case 'rec': return `record(v${x[1]}, v${x[2]})`;
			default: return `$effect.tracking() ? ${js(x[2])} : ${js(x[1])}`;
		}
	};
	/** @param {string} name @param {any[]} script @param {Node[]} template @param {number[]} scope @param {boolean} root */
	const write = (name, script, template, scope, root) => {
		/** @type {string[]} */
		const imports = [];
		/** @param {Node[]} l @param {number[]} scope @returns {string} */
		const nodes = (l, scope) => l.map((n) => node(n, scope)).join('');
		/** @param {Node} n @param {number[]} scope @returns {string} */
		const node = (n, scope) => {
			switch (n[0]) {
				case 'text': return n[1];
				case 'expr': {
					const tag = `{${n[1] ? 'await ' : ''}${js(n[2])}}`;
					return blocks && /\b(say|record)\(/.test(tag) ? `{#if true}${tag}{/if}` : tag;
				}
				case 'if': return `{#if ${n[1] ? 'await ' : ''}${js(n[2])}}${nodes(n[3], scope)}${n[4].length ? `{:else}${nodes(n[4], scope)}` : ''}{/if}`;
				case 'el': return `<${n[1]}>${nodes(n[2], scope)}</${n[1]}>`;
				case 'head': return `<svelte:head>${nodes(n[1], scope)}</svelte:head>`;
				case 'title': return `<title>${nodes(n[1], scope)}</title>`;
				case 'comp': {
					const child = `${file}_${++parts}`;
					imports.push(child);
					write(child, n[1], n[2], scope, false);
					return `<${child} ${scope.map((v) => `{v${v}} `).join('')}/>`;
				}
				default: {
					const [, p, table, content] = n;
					const id = `s${ids++}`;
					const params = `(v${p.x}, v${p.r})`;
					const inner = [...scope, p.x, p.r];
					let attributes = p.onerror ? ` onerror={${js(p.onerror)}}` : '';
					let [before, own] = ['', ''];
					for (const [prop, params1, scope1] of /** @type {const} */ ([['failed', params, inner], ['pending', '()', scope]])) {
						if (!p[prop]) continue;
						if (p[prop][0] === 'own') own += `{#snippet ${prop}${params1}}${nodes(table[p[prop][1]], scope1)}{/snippet}`;
						else {
							const x = p[prop][1];
							attributes += ` ${prop}={${js(x, id)}}`;
							if (Array.isArray(x[1]) && x[1][0] === 'snippet') before += `{#snippet ${id}_${x[1][1]}${params1}}${nodes(table[x[1][1]], scope1)}{/snippet}`;
						}
					}
					return `${before}<svelte:boundary${attributes}>${nodes(content, scope)}${own}</svelte:boundary>`;
				}
			}
		};
		const names = script.map((/** @type {any} */ s) => s[0]);
		const statements = script.map((/** @type {any} */ [n, x]) => `\tconst v${n} = ${js(x)};\n`).join('');
		const body = nodes(template, [...scope, ...names]);
		const used = [...new Set((statements + body).match(/\b(called|fail|handler|name|promise|record|say|thenable)(?=\()/g) ?? [])].sort();
		const lines = [
			...(used.length ? [`\timport { ${used.join(', ')} } from './lib.js';\n`] : []), ...imports.map((c) => `\timport ${c} from './${c}.svelte';\n`),
			...(!root && scope.length ? [`\tlet { ${scope.map((v) => `v${v}`).join(', ')} } = $props();\n`] : []), statements
		].join('');
		out.set(`${name}.svelte`, `${lines ? `<script>\n${lines}</script>\n\n` : ''}${body}\n`);
	};
	write(file, [], template, [], true);
}

const LIB = `/** What user code did. */
export const log = [];
/** The name of a value. */
export function name(v) {
	if (v instanceof TypeError) return 'TypeError';
	if (v instanceof Error) return /svelte\\.dev\\/e\\/(\\w+)/.exec(v.message)?.[1] ?? v.message.split('\\n')[0];
	return typeof v === 'object' && v !== null && 'then' in v ? 'thenable' : typeof v === 'function' ? 'function' : String(v);
}
export function fail(message) {
	throw new Error(message);
}
export function say(s, value = () => s) {
	log.push(s);
	return value();
}
/** Calls the function that a failed snippet gets on the server. */
export const called = (f) => (f.length === 0 && f() === undefined ? 'called' : fail('returned'));

/** The functions that settle the promises of the browser, by name. */
export const settle = {};
const later = (id, ok, value) => (resolve, reject) => {
	const run = ok === undefined ? () => {} : ok ? () => resolve(value) : () => reject(new Error(value));
	if (settle.wait) (settle[id] ??= []).push(run);
	else run();
};
export function promise(id, ok, value) {
	const p = new Promise(later(id, ok, value));
	p.catch(() => {});
	return p;
}
export const thenable = (id, ok, value) => ({ then: later(id, ok, value) });

/** The reset functions, in the order in which this module gets them. */
const resets = [];
function number(reset) {
	if (!resets.includes(reset)) resets.push(reset);
	return resets.indexOf(reset);
}
export function record(value, reset) {
	log.push(\`snippet(\${name(value)}, reset \${number(reset)})\`);
	return '';
}
export const handler = (id, message) => (...args) => {
	log.push(\`\${id}(\${name(args[0])}, reset \${number(args[1])}\${args.length === 2 ? '' : \`, \${args.length} arguments\`})\`);
	if (message) fail(message);
};
/** \`transformError\`: \`table\` says what it does with an exception, by its name; the result for another one is the string T(name). */
export const transform = (table) => table && ((...args) => {
	log.push(\`transform \${args.map(name)}\`);
	const [, does, value] = table.find(([e]) => e === name(args[0])) ?? [, 'return', \`T(\${name(args[0])})\`];
	if (does === 'throw') fail(value);
	return Array.isArray(value) ? (value[0] === 'promise' ? promise : thenable)(value[1], ...(value[2] ?? [])) : value;
});
/** Starts a new log. */
export function reset() {
	log.length = resets.length = 0;
	for (const k in settle) delete settle[k];
}
`;

const SERVER_MAIN = (/** @type {number} */ n) => `import { render } from 'svelte/server';
import { log, name, reset, transform } from './lib.js';
${Array.from({ length: n }, (_, i) => `import P${i} from './P${i}.svelte';\n`).join('')}
const programs = [${Array.from({ length: n }, (_, i) => `P${i}`).join(', ')}];
const text = (html) => html.replace(/<!--.*?-->/gs, '');

/** Renders a program and reads (\`sync\`) or awaits (\`async\`) the result. */
export async function run(program, mode, table) {
	reset();
	let result;
	try {
		const rendered = render(programs[program], { transformError: transform(table) });
		const never = mode === 'async' && table?.some((r) => r[2]?.[2] === null) && new Promise((f) => setTimeout(f, 20));
		const { head, body } = mode === 'sync' ? rendered : ((await (never ? Promise.race([rendered, never]) : rendered)) ?? {});
		result = body === undefined ? { never: true } : { head: text(head), body: text(body) };
	} catch (e) {
		result = { threw: name(e) };
	}
	return { log: log.slice(), ...result };
}
`;

const HYDRATE_MAIN = (/** @type {number} */ n, /** @type {boolean} */ async, /** @type {any[]} */ tables) => `<script>
	import { render } from 'svelte/server';
	import { flushSync, hydrate, unmount } from 'svelte';
	import * as lib from './lib.js';
${Array.from({ length: n }, (_, i) => `\timport P${i} from './P${i}.svelte';\n`).join('')}
	const programs = [${Array.from({ length: n }, (_, i) => `P${i}`).join(', ')}];
	export const api = { flushSync, hydrate, unmount, lib, programs };

	// The harness renders this component before it hydrates it: the instance on the server renders the programs.
	const tables = [${tables.map(literal).join(', ')}];
	globalThis.__pkg16_14 ??= programs.map((P, i) => {
		const rendered = render(P, { transformError: lib.transform(tables[i]) });
		return ${async ? 'rendered.then((r) => r.body)' : 'rendered.body'};
	});
</script>

<p>main</p>
`;

const HYDRATE_TEST = `	async test({ instance, assert, document, level, warnings }) {
		const { flushSync, hydrate, lib, programs, unmount } = instance.api;
		const output = await Promise.all(globalThis.__pkg16_14);
		delete globalThis.__pkg16_14;
		for (const [i, { client, alter, recover, ops, server, start, steps, mismatch }] of runs.entries()) {
			const target = document.createElement('div');
			target.innerHTML = output[i];
			const old = new Set(target.querySelectorAll('*'));
			assert.equal(target.innerHTML.replace(/<!--.*?-->/gs, ''), server, i + ': server');
			if (alter) [...old][alter - 1].before(document.createElement('span'));
			document.body.append(target);
			const dump = (n) => [...n.childNodes].map((c) => (c.nodeType === 3 ? c.data : c.nodeType === 1 ? \`<\${c.localName}\${old.has(c) ? '*' : ''}>\${dump(c)}</\${c.localName}>\` : '')).join('');
			let app;
			const perform = async (f) => {
				let threw = {};
				try {
					await f();
				} catch (e) {
					threw = { threw: lib.name(e) };
				}
				return { log: lib.log.splice(0), ...threw, ...(app ? { doc: dump(target) } : {}) };
			};
			const does = {
				// microtasks only: a call in a later task of the event loop comes too late
				micro: async () => {
					for (let k = 0; k < 100; k++) await null;
				},
				flush: () => flushSync(),
				unmount: () => unmount(app),
				settle: (names) => names.forEach((n) => lib.settle[n]?.splice(0).forEach((f) => f()))
			};
			lib.reset();
			lib.settle.wait = true;
			warnings.length = 0;
			// the result is taken before any microtask runs
			let first;
			try {
				app = hydrate(programs[i], { target, recover, transformError: lib.transform(client) });
				first = { log: lib.log.splice(0), doc: dump(target) };
			} catch (e) {
				first = { log: lib.log.splice(0), threw: lib.name(e) };
			}
			assert.deepEqual(first, start, i + ': hydrate');
			if (level === 'reference') assert.deepEqual(warnings, mismatch ? ['hydration_mismatch'] : [], i + ': warnings');
			for (const [k, [name, ...args]] of ops.entries()) {
				const result = await perform(() => does[name](...args));
				if (name === 'settle') delete steps[k].doc, delete result.doc;
				assert.deepEqual(result, steps[k], \`\${i}: \${k} \${name}\`);
			}
			if (app && !ops.some((o) => o[0] === 'unmount')) await unmount(app);
			target.remove();
		}
	}
`;

/** A JavaScript literal. @param {any} v @returns {string} */
function literal(v) {
	if (Array.isArray(v)) return `[${v.map(literal).join(', ')}]`;
	if (v && typeof v === 'object') return `{ ${Object.entries(v).filter(([, w]) => w !== undefined).map(([k, w]) => `${k}: ${literal(w)}`).join(', ')} }`;
	return typeof v === 'string' ? `'${v.replaceAll('\\', '\\\\').replaceAll("'", "\\'")}'` : String(v);
}

// ---- output -------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
for (const x of cases) {
	const outs = expected(x);
	/** @type {Map<string, string>} */
	const sources = new Map([['lib.js', LIB]]);
	const header = `// Generated by tools/lean-packages/16-special-elements-14.js from the Lean model. Do not edit: regenerate.\nimport { defineTest } from '#harness';\n`;
	const common = `	spec: [${x.spec.map(str).join(', ')}],
	description: ${literal(x.what)},
	kind: 'runtime',
	modes: ['${x.renders ? 'server' : 'hydrate'}'],
${x.async ? '\tcompileOptions: { experimental: { async: true } },\n' : ''}`;
	if (x.renders) {
		x.renders.forEach((r, i) => component(`P${i}`, r.template, sources));
		sources.set('main.svelte.js', SERVER_MAIN(x.renders.length));
		const runs = x.renders.flatMap((r, i) => r.runs.map(([mode, table]) => [i, mode, table]));
		sources.set('test.js', `${header}
/** The program, how its result is used, and what \`transformError\` does; what is logged, and the result. */
const runs = [
${runs.map((r, i) => `\t[${literal(r)}, ${literal(outs[i])}]`).join(',\n')}
];

export default defineTest({
${common}
	async testServer({ assert, module }) {
		for (const [[program, mode, table], { log, ...expected }] of runs) {
			const { log: actual, ...result } = await module.run(program, mode, table);
			const label = \`program \${program}, \${mode}, \${JSON.stringify(table)}\`;
			assert.deepEqual(result, expected, label);
${x.loose ? `			if (mode === 'sync') assert.deepEqual(actual, log, label);
			// content that is rendered at the same time may do more, and in another order
			else for (const line of log) assert.ok(actual.includes(line) && actual.splice(actual.indexOf(line), 1), label + ': ' + line);
` : x.async ? `			// the order of what content does that is rendered at the same time is not specified
			assert.deepEqual(mode === 'sync' ? actual : actual.sort(), mode === 'sync' ? log : log.sort(), label);
` : `			assert.deepEqual(actual, log, label);
`}		}
	}
});
`);
	} else {
		const hs = x.hydrations ?? [];
		hs.forEach((h, i) => component(`P${i}`, h.template, sources, true));
		sources.set('main.svelte', HYDRATE_MAIN(hs.length, x.async, hs.map((h) => h.server ?? null)));
		sources.set('test.js', `${header}
/** For each program: the options of \`hydrate\`, the change of the server output, the operations, and what the model gives. */
const runs = [
${hs.map((h, i) => {
	const { server, start, warnings, steps } = outs[i];
	return `\t{
		client: ${literal(h.client ?? null)}, alter: ${h.alter?.[1] ?? null}, recover: ${h.recover}, ops: ${literal(h.ops)}, mismatch: ${warnings.length > 0},
		server: ${literal(server)},
		start: ${literal(start)},
		steps: [${steps.length ? `\n${steps.map((/** @type {any} */ s) => `\t\t\t${literal(s)}`).join(',\n')}\n\t\t` : ''}]
	}`;
}).join(',\n')}
];

export default defineTest({
${common}	html: '<p>main</p>',
	// the warnings of the hydrate mode are checked in test()
	runtimeWarnings: { client: [] },
${HYDRATE_TEST}});
`);
	}
	for (const [f, s] of sources) files.set(`${x.name}/${f}`, s);
}

/** @param {string} dir @returns {string[]} */
const walk = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const present = walk(OUT).map((p) => path.relative(OUT, p));
const extra = present.filter((p) => !files.has(p));
if (check) {
	const wrong = [...files].filter(([p, s]) => !present.includes(p) || fs.readFileSync(path.join(OUT, p), 'utf8') !== s).map(([p]) => p);
	if (wrong.length || extra.length) {
		console.error(`${KEY}: out of date: ${[...wrong, ...extra].join(', ')}`);
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests, up to date`);
} else {
	for (const p of extra) fs.rmSync(path.join(OUT, p));
	for (const d of new Set(extra.map((p) => path.join(OUT, path.dirname(p))))) if (!fs.readdirSync(d).length) fs.rmdirSync(d);
	for (const [p, s] of files) {
		fs.mkdirSync(path.join(OUT, path.dirname(p)), { recursive: true });
		fs.writeFileSync(path.join(OUT, p), s);
	}
	console.log(`${KEY}: ${cases.length} tests, ${files.size} files`);
}
