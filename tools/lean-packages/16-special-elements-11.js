#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-11) for `<svelte:boundary>` from the Lean
 * model (formal/lean/SvelteRender/Pkg16SpecialElements11*.lean, `svelte-model boundary`): the content and the
 * properties of a boundary, and which boundary takes an exception of a template expression, a block, a component script,
 * an effect, a derived, an event handler or a timer.
 *
 * A test mounts a component and performs operations; after each it compares one list: what user code logged (effects,
 * scripts, handlers and `onerror`), the exception that left `mount`, the flush or a handler, and the document. An element
 * is `#n`, where n is its place in the order in which the elements first appear in the document, so that the list tells
 * whether it is the same one as before.
 *
 *   node tools/lean-packages/16-special-elements-11.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model. PKG_FUZZ=<first seed>,<count> and PKG_OUT=<directory> write random
 * tests to another directory instead (PKG_BLOCKS=each or element: with other blocks).
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-16-special-elements-11';
const OUT = process.env.PKG_OUT ?? path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const [CONTENT, PROPS, WINS, PENDING, ABLE, RENDER, UPDATE, EFFECT, OUTSIDE, NESTED, NONE, NONE_UPDATE, NOT_CAUGHT] = [
	'content', 'snippet-props', 'snippet-wins', 'pending-sync', 'able', 'catch.render', 'catch.update', 'catch.effect',
	'catch.update-outside-derived', 'nested', 'no-handler', 'no-handler-update', 'not-caught'
].map((x) => `svelte-boundary.${x}`);

/**
 * A signal: a source by its number, or a derived in scope, 0 being the one declared last. A function: see the header of
 * Pkg16SpecialElements11Command.lean.
 * @typedef {['s' | 'd', number]} Sig
 * @typedef {{ label: string, reads: Sig[], boom?: [number, string, string] | [string], is?: string }} Fn
 * @typedef {'null' | 'falsy' | 'junk' | { fn: string } | [number, string, any, any]} Prop
 * @typedef {['derived' | 'run' | 'pre' | 'effect' | 'later', Fn]} Decl
 * @typedef {['lit', string] | ['err'] | ['wait'] | ['text', Fn] | ['el', string, Fn | null, Node[]] | ['if', Fn, Node[], Node[]] | ['comp', Decl[], Node[]] | ['snip', string, Node[]] | ['bnd', { onerror?: Prop, failed?: Prop, pending?: Prop }, Node[], Node[]]} Node
 * @typedef {['set', string] | ['click' | 'timer', number]} Op
 */
/**
 * `env` and the operand of `set` have one character for each source: its value. `blocks` writes the program with other
 * blocks that mean the same: 'each': an if block is an each block over a list of one or no items, and an expression is in
 * `{@html}`; 'element': an if block with one element is a `<svelte:element>` whose tag can be null, and one with two equal
 * branches a key block.
 * @typedef {{ name: string, spec: string[], what: string, template: Node[], env?: string, ops?: Op[], async?: boolean, server?: { transform: string | null }, falsy?: string, blocks?: 'each' | 'element' }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {Case} x */
const add = (x) => cases.push(x);

/** @type {Sig} */ const A = ['s', 0];
/** @type {Sig} */ const B = ['s', 1];
/** @type {Sig} */ const D = ['d', 0];
/** A function that reads signals. @param {string} label @param {...Sig} reads @returns {Fn} */
const f = (label, ...reads) => ({ label, reads });
/** A function that throws when its last signal has a value. @param {string} label @param {string} v @param {...Sig} reads @returns {Fn} */
const bad = (label, v, ...reads) => ({ label, reads, boom: [reads.length - 1, v, `${label}!`] });
/** A function that always throws. @param {string} label @returns {Fn} */
const always = (label) => ({ label, reads: [], boom: [`${label}!`] });
/** A condition: whether the last signal has a value. @param {string} v @param {...Sig} reads @returns {Fn} */
const is = (v, ...reads) => ({ label: 'c', reads, is: v });
/** @param {Fn} fn @returns {Node} */
const text = (fn) => ['text', fn];
/** @param {string} s @returns {Node} */
const lit = (s) => ['lit', s];
/** @param {string} tag @param {...Node} kids @returns {Node} */
const el = (tag, ...kids) => ['el', tag, null, kids];
/** A button with an event handler. @param {Fn} fn @param {...Node} kids @returns {Node} */
const button = (fn, ...kids) => ['el', 'button', fn, kids];
/** @param {Decl[]} decls @param {...Node} kids @returns {Node} */
const comp = (decls, ...kids) => ['comp', decls, kids];
/** @param {string} name @param {...Node} kids @returns {Node} */
const snip = (name, ...kids) => ['snip', name, kids];
/** @param {string} n @returns {Node} */
const failed = (n) => snip('failed', el('i', lit(`${n} `), ['err']));
/** @param {string} n @returns {Prop} */
const fn = (n) => ({ fn: n });
/** @param {{ onerror?: Prop, failed?: Prop, pending?: Prop }} as @param {Node[]} kids @param {Node[]} [outer] @returns {Node} */
const bnd = (as, kids, outer = []) => ['bnd', as, outer, kids];
/** @param {...string} envs @returns {Op[]} */
const sets = (...envs) => envs.map((e) => ['set', e]);

/** One of everything, without exceptions; `x` tells the copies apart. @param {string} x @returns {Node[]} */
const plenty = (x) => [
	lit(`${x} `), text(f('t', A)), el('p', text(f('u', B)), el('b', lit('b'))),
	['if', is('1', A), [el('u', lit('yes')), comp([['derived', f('e', B)], ['effect', f(`${x}-in-if`, D)]], text(f('v', D)))], [el('s', lit('no'))]],
	comp([['derived', f('d', A)], ['pre', f(`${x}-pre`, D)], ['effect', f(`${x}-effect`, B)], ['run', f(`${x}-run`, A)]], el('q', text(f('w', D, B)))),
	button(f(`${x}-click`, A), lit('go')), snip('other', lit('not rendered'))
];
add({
	name: 'content', spec: [CONTENT, PROPS],
	what: 'the content of a boundary, with whatever properties, is what the same nodes are without it, in place, at the mount and after changes; its snippet blocks failed and pending are not in the document',
	template: [
		el('main', ...plenty('out')), el('main', bnd({}, plenty('bare'))), el('main', lit('['), bnd({ onerror: fn('h') }, [failed('no'), ...plenty('in'), snip('pending', lit('no'))]), lit(']')),
		bnd({ onerror: 'junk', failed: 'junk' }, [bnd({}, plenty('nested'))])
	],
	env: '00', ops: [...sets('10', '11', '01', '02'), ['click', 0], ['click', 2], ...sets('12')]
});

// ---- properties --------------------------------------------------------------------------------
add({
	name: 'snippet-wins', spec: [WINS, PROPS],
	what: 'a failed snippet block is used, and not the attribute: a function, a falsy value, or one that changes; without a snippet block the attribute is used; a failed snippet in a nested element is no property',
	template: [
		bnd({ failed: fn('s1') }, [failed('block1'), text(bad('t1', '1', A))], [snip('s1', lit('attribute1'))]),
		bnd({ failed: 'null' }, [text(bad('t2', '1', A)), failed('block2')]),
		bnd({ failed: [0, '0', fn('s3'), 'junk'] }, [text(bad('t3', '1', A)), failed('block3')], [snip('s3', lit('attribute3'))]),
		bnd({ failed: fn('s4') }, [text(bad('t4', '1', A))], [snip('s4', lit('attribute4 '), ['err'])]),
		bnd({ onerror: fn('h5') }, [el('p', failed('no property'), text(bad('t5', '1', A)))])
	],
	env: '0', ops: sets('1')
});
for (const [name, transform] of /** @type {const} */ ([['snippet-wins-server', 'T '], ['no-transform-server', null]]))
	add({
		name, spec: transform ? [WINS, PROPS] : [PROPS], server: { transform },
		what: transform ? 'on the server, too, the failed snippet block is used and not the attribute' : 'on the server, the properties of a boundary are not in the output, also when an attribute gives them; a pending snippet block replaces the content',
		template: transform
			? [
					el('p', bnd({ failed: fn('s1') }, [failed('block1'), text(always('t1'))], [snip('s1', lit('attribute1'))])), bnd({ failed: 'null' }, [el('b', lit('x')), text(always('t2')), failed('block2')]),
					bnd({ failed: fn('s3') }, [text(always('t3'))], [snip('s3', lit('attribute3'), ['err'])]), bnd({ failed: 'falsy' }, [text(f('t4', A)), failed('block4')])
				]
			: [el('p', bnd({}, [failed('no'), text(f('t', A))])), bnd({}, [text(always('t2')), snip('pending', el('b', lit('wait')))]), bnd({ pending: 'null', failed: fn('s') }, [text(f('u', A))], [snip('s', lit('no'))])],
		env: '0'
	});
add({
	name: 'pending-sync', spec: [PENDING, PROPS],
	what: 'outside async mode a pending snippet, given by a block or an attribute, is not rendered and nothing in it runs, also when it would throw; the content is shown',
	template: [
		bnd({}, [el('p', text(f('t', A))), snip('pending', lit('no'), comp([['run', f('no', A)]], text(always('no'))))]),
		bnd({ pending: fn('s') }, [comp([['effect', f('e', A)]], el('p', lit('content')))], [snip('s', text(always('no')))]),
		bnd({ onerror: fn('h'), pending: 'junk' }, [text(bad('t2', '1', A))])
	],
	env: '0', ops: sets('1', '2')
});
add({
	name: 'pending-async', spec: [WINS, UPDATE, RENDER], async: true,
	what: 'in async mode, content with a pending await is not shown; the pending snippet block is, and not the attribute; an exception of an update of the pending snippet goes to the boundary around, and one of its creation to the boundary itself',
	template: [
		bnd({ onerror: fn('h0'), failed: fn('s0') }, [
			bnd({ onerror: fn('h1'), pending: fn('s1') }, [el('b', ['wait']), snip('pending', el('p', text(bad('p1', '1', A))))], [snip('s1', lit('attribute'))])
		], [snip('s0', lit('outer '), ['err'])]),
		bnd({ onerror: fn('h2') }, [bnd({ onerror: fn('h3'), pending: 'junk' }, [failed('own'), ['wait'], snip('pending', text(always('p3')))])]),
		bnd({ pending: fn('s4') }, [['wait']], [snip('s4', el('u', text(f('p4', A))))])
	],
	env: '0', ops: sets('2', '1')
});

// ---- which boundary is able to handle errors ---------------------------------------------------
for (const [n, falsy] of /** @type {const} */ ([['', 'false'], ['-zero', '0']]))
	add({
		name: `able${n}`, spec: [ABLE, NONE, NESTED], falsy,
		what: `a boundary takes an exception exactly if its onerror or its failed is truthy, whatever the type of the value (falsy is ${falsy}); otherwise the next boundary around it does`,
		template: /** @type {[Prop, Prop][]} */ ([['null', 'null'], ['falsy', 'falsy'], ['falsy', 'null'], ['null', 'falsy'], [fn('own'), 'falsy'], ['null', fn('s')]]).map(([onerror, failed], i) =>
			bnd({ onerror: fn(`around${i}`) }, [el('p', lit('p')), bnd({ onerror, ...(i === 2 ? {} : { failed }) }, [text(bad(`t${i}`, '1', A))], i === 5 ? [snip('s', lit('own '), ['err'])] : [])])
		),
		env: '0', ops: sets('1')
	});
add({
	name: 'able-type-error', spec: [ABLE, NESTED],
	what: 'a boundary with a truthy property that is no function takes the exception; the TypeError of the call goes to the boundary around it, as does that of a falsy onerror, which is not nullish',
	template: /** @type {[Prop, Prop][]} */ ([['junk', 'null'], ['null', 'junk'], ['falsy', fn('s')], [fn('own'), 'junk']]).map(([onerror, failed], i) =>
		bnd({ onerror: fn(`around${i}`) }, [bnd({ onerror, failed }, [text(bad(`t${i}`, '1', A))], [snip('s', lit('no'))])])
	),
	env: '0', ops: sets('1')
});
add({
	name: 'able-current', spec: [ABLE, NESTED, UPDATE],
	what: 'the properties count with their value at the time of the exception: here source b decides which of two boundaries takes it',
	template: [0, 1].flatMap((i) => [
		bnd({ onerror: fn(`around${i}`) }, [bnd({ onerror: [1, `${i}`, fn(`inner${i}`), 'null'] }, [text(bad(`t${i}`, '1', A))])]),
		bnd({ onerror: fn(`outside${i}`) }, [bnd({ failed: [1, `${i}`, fn(`s${i}`), 'falsy'] }, [comp([['effect', bad(`e${i}`, '1', A)]], lit('content'))], [snip(`s${i}`, el('i', ['err']))])])
	]),
	env: '00', ops: sets('01', '11')
});

// ---- which exceptions ---------------------------------------------------------------------------
/** The places where an exception comes from; `shown` is the value of source a for which the block has content. @param {(l: string) => Fn} t @param {string} shown @returns {[string, Node[]][]} */
const places = (t, shown) => [
	['expression', [el('p', text(t('expression')))]],
	['block', [['if', { ...t('block'), is: '0' }, [el('u', lit('u'))], []]]],
	['in-block', [['if', is(shown, A), [el('u', text(t('in-block')))], []]]],
	['script', [comp([['run', t('script')]], lit('c'))]],
	['nested-script', [el('p', comp([['pre', f('before', B)]], comp([['run', t('nested')]], lit('c'))))]],
	['pre', [comp([['pre', t('pre')]], lit('c'))]],
	['effect', [comp([['effect', t('effect')]], lit('c'))]],
	['derived', [comp([['derived', t('derived')]], text(f('d', D)))]]
];
/** Blocks with two equal branches: a key block. @param {(l: string) => Fn} t @param {string} shown @returns {[string, Node[]][]} */
const keys = (t, shown) => [['key', { ...t('key'), is: '0' }, lit('u')], ['in-key', is(shown, A), text(t('in-key'))]].map(([n, c, x]) => [n, [['if', c, [el('u', x)], [el('u', x)]]]]);
for (const [name, spec, t, what, blocks] of /** @type {[string, string[], (l: string) => Fn, string, Case['blocks']][]} */ ([undefined, 'each', 'element'].flatMap((blocks) => [
	['catch-create', [RENDER, EFFECT, NESTED], always, 'thrown while the content is created, or by the first run of an effect', blocks],
	['catch-update', [UPDATE, EFFECT, NESTED], (/** @type {string} */ l) => bad(l, '1', A), 'thrown after a change by an expression, a condition, new content of a block, an effect or a derived', blocks]
])))
	add({
		name: blocks ? `${name}-${blocks}` : name, spec, blocks,
		what: `${blocks === 'each' ? 'with each blocks and `{@html}`: ' : blocks ? 'with a dynamic element and key blocks: ' : ''}an exception ${what}, is taken by the innermost boundary that is able to handle errors, for each place it can come from; the boundary without properties and the outer ones are not affected; the rest is mounted and updated`,
		template: [
			bnd({ onerror: fn('outermost') }, [
				...[...places(t, name === 'catch-create' ? '0' : '1'), ...(blocks === 'element' ? keys(t, name === 'catch-create' ? '0' : '1') : [])].flatMap(([n, nodes]) => [bnd({ onerror: fn(n) }, [failed(n), el('b', text(f(n, B))), bnd({}, [...nodes, el('s', lit('after'))])])]),
				comp([['effect', f('last', A)]], el('p', text(f('rest', A))))
			])
		],
		env: '00', ops: name === 'catch-create' ? sets('01', '11') : sets('10', '11')
	});
add({
	name: 'catch-created-later', spec: [RENDER, UPDATE, EFFECT, NESTED],
	what: 'exceptions of content that a block creates in an update go to the innermost boundary, inside the block or around it',
	template: [
		bnd({ onerror: fn('around') }, [el('p', lit('p')), ['if', is('1', A), [
			bnd({ onerror: fn('inside') }, [comp([['effect', always('effect')]], lit('c')), failed('inside')]), bnd({ failed: 'falsy' }, [el('u', lit('u'))]), text(bad('t', '1', B))
		], [lit('no')]]]),
		bnd({}, [failed('second'), ['if', is('1', A), [comp([['pre', always('pre')]])], []]])
	],
	env: '00', ops: sets('10', '11', '01')
});

// ---- no boundary --------------------------------------------------------------------------------
for (const [n, nodes] of places(always, '0').filter(([n]) => ['expression', 'nested-script', 'effect'].includes(n)))
	add({
		name: `uncaught-create-${n}`, spec: [NONE, n === 'effect' ? EFFECT : RENDER],
		what: `without a boundary that is able to handle errors, an exception thrown when the content is created leaves ${n === 'effect' ? 'the flush that runs the effect, and the document stays' : '`mount`'}`,
		template: [el('p', lit('p')), bnd({}, [bnd({ onerror: 'null', failed: 'falsy' }, [el('b', lit('b')), ...nodes]), el('u', lit('u'))])], env: '00'
	});
for (const blocks of /** @type {const} */ ([undefined, 'each', 'element'])) for (const [n, nodes] of places((l) => bad(l, '1', A), '1').filter(([n]) => (blocks ? ['block', 'in-block'] : ['expression', 'block', 'in-block', 'pre', 'effect', 'derived']).includes(n)))
	add({
		name: `uncaught-update-${n}${blocks ? `-${blocks}` : ''}`, blocks, spec: [NONE_UPDATE, NONE],
		what: 'an exception of an update that no boundary takes leaves the flush: the content of the boundaries stays as it was before that update; what comes before it in the document has been updated, what comes after it has not',
		template: [el('p', text(f('before', A))), bnd({ onerror: [0, '1', 'null', fn('h')] }, [bnd({}, [el('b', text(f('first', A))), ...nodes, el('u', text(f('after', A)))])]), text(f('last', A))],
		env: '00', ops: sets('02', '12')
	});

// ---- deriveds of an owner outside the boundary --------------------------------------------------
/** Readers of the derived D in their own boundaries. @param {string} x @param {...Sig} reads @returns {Node[]} */
const readers = (x, ...reads) => [
	bnd({ onerror: fn(`${x}-text`) }, [el('b', text(f('t', ...reads)))]), bnd({ onerror: fn(`${x}-if`) }, [['if', is('d:0', ...reads), [el('u', lit('u'))], [el('s', lit('s'))]]]),
	bnd({ onerror: fn(`${x}-effect`) }, [comp([['effect', f(`${x}-e`, ...reads)]], lit('c'))])
];
add({
	name: 'outside-owner-boundary', spec: [OUTSIDE, UPDATE, NESTED],
	what: 'the exception of a derived goes to the innermost able boundary around the component that declares it, not to the boundary of the reaction that reads it, whether the reaction is only checked or runs',
	template: [
		bnd({ onerror: fn('owner1') }, [bnd({}, [comp([['derived', bad('d', '1', A)]], el('p', lit('p')), ...readers('checked', D))])]),
		bnd({ onerror: fn('owner2') }, [comp([['derived', bad('d', '1', A)]], ...readers('runs', A, D))]),
		bnd({ onerror: fn('owner3') }, [comp([['derived', bad('d', '1', A)]], comp([['derived', f('d2', D)]], ...readers('chain', D)))]), text(f('rest', A))
	],
	env: '0', ops: sets('2', '1')
});
for (const [n, reads, what] of /** @type {[string, Sig[], string][]} */ ([
	['checked', [D], 'when a reaction in a boundary reads only that derived, the exception is thrown to the check of the reaction and leaves the flush'],
	['runs', [B, D], 'when a source that the reaction reads has changed too, it runs, the derived throws in its function, and its boundary takes the exception, for each reader'],
	['reads-after', [D, B], 'the same holds when the reaction reads that source after the derived']
]))
	add({
		name: `outside-no-boundary-${n}`, spec: [OUTSIDE, n === 'checked' ? NONE : UPDATE],
		what: `the owner of a derived has no able boundary around it: ${what}`,
		template: [bnd({}, [comp([['derived', bad('d', '1', A)]], el('p', text(f('p', B))), ...readers('r', ...reads))])], env: '00', ops: n === 'checked' ? sets('20', '10') : sets('21', '12')
	});
add({
	name: 'outside-shared', spec: [OUTSIDE, UPDATE, NESTED],
	what: 'the derived is evaluated once: the first reaction runs because a source changed, and its boundary takes the exception; the next one reads only the derived, which holds the exception now, so it runs and throws in its own function',
	template: [comp([['derived', bad('d', '1', A)]], bnd({ onerror: fn('first') }, [text(f('t', A, D))]), bnd({ onerror: fn('second') }, [text(f('u', D))]), bnd({}, [failed('third'), comp([['effect', f('e', D)]], lit('c'))]))],
	env: '0', ops: sets('1')
});
add({
	name: 'inside-derived', spec: [OUTSIDE, RENDER],
	what: 'the exception of a derived whose owner is in the content goes to the boundary, also when a reaction is only checked; one that is read for the first time while its owner is created goes to the boundary of the reader',
	template: [
		bnd({ onerror: fn('content') }, [comp([['derived', bad('d', '1', A)]], bnd({}, [text(f('t', D))]))]),
		bnd({ onerror: fn('owner') }, [comp([['derived', always('e')]], bnd({ onerror: fn('reader') }, [text(f('u', D))]), el('p', lit('p')))]),
		bnd({ onerror: fn('owner2') }, [comp([['derived', always('g')]], bnd({ onerror: fn('reader2') }, [comp([['effect', f('w', D)]], lit('c'))]), el('p', lit('p')))])
	],
	env: '0', ops: sets('1')
});

// ---- outside the rendering process --------------------------------------------------------------
add({
	name: 'not-caught', spec: [NOT_CAUGHT],
	what: 'an exception of an event handler or of a callback of a timer in the content of a boundary is reported as it is without the boundary; nothing changes, and later updates and exceptions of the content are handled as before',
	template: [
		button(bad('click0', '1', B), lit('b')), comp([['later', bad('timer0', '1', B)]]),
		bnd({ onerror: fn('h') }, [failed('no'), button(bad('click1', '1', B), text(f('t', A, B))), comp([['derived', f('d', B)], ['later', bad('timer1', 'd:1', D)], ['effect', f('e', A)]], button(always('click2'), el('b', lit('b')))), text(bad('u', '2', A))])
	],
	env: '01', ops: [['click', 0], ['click', 1], ['click', 2], ['timer', 0], ['timer', 1], ...sets('10'), ['click', 1], ['click', 2], ['timer', 1], ...sets('20')]
});

// ---- random components --------------------------------------------------------------------------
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
/** @param {number} seed @returns {Case} */
function random(seed) {
	const r = rng(seed * 7919);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[Math.floor(r() * xs.length)];
	let n = 0;
	/** @param {number} scope @param {number} p the probability of a function that can throw @returns {Fn} */
	const func = (scope, p) => {
		const label = `f${n++}`;
		/** @type {Sig[]} */
		const reads = Array.from({ length: 1 + Math.floor(r() * 2) }, () => (scope && r() < 0.6 ? ['d', Math.floor(r() * scope)] : ['s', Math.floor(r() * 3)]));
		const at = reads.findIndex(([k]) => k === 's');
		return r() < p && at >= 0 ? { label, reads, boom: [at, pick(['1', '2']), `${label}!`] } : { label, reads };
	};
	/**
	 * A constant: when a property reads state and the boundary takes an exception of the creation of its content, whether a
	 * change of that state creates the content again is implementation-defined (Annex E).
	 * @param {string} name @returns {Prop}
	 */
	const prop = (name) => pick(/** @type {Prop[]} */ (['null', fn(name), fn(name), 'falsy', ...(r() < 0.3 ? ['junk'] : [])]));
	/** @param {number} depth @param {number} scope @returns {Node[]} */
	const nodes = (depth, scope) => Array.from({ length: depth === 0 ? 3 : Math.floor(r() * 3) + (depth === 1 ? 1 : 0) }, () => {
		const k = r();
		if (depth > 4 || k < 0.2) return text(func(scope, 0.35));
		if (k < 0.3) return el(pick(['b', 'u', 's']), ...nodes(depth + 1, scope));
		if (k < 0.36) return button(func(scope, 0.4), text(func(scope, 0.35)));
		if (k < 0.5) return ['if', { ...func(scope, 0.3), is: pick(['0', '1']) }, nodes(depth + 1, scope), r() < 0.5 ? nodes(depth + 1, scope) : []];
		if (k < 0.75) {
			/** @type {Decl[]} */
			const decls = [];
			let inner = scope;
			for (let i = Math.floor(r() * 4); i > 0; i--) {
				const kind = pick(/** @type {Decl[0][]} */ (['derived', 'derived', 'effect', 'pre', 'run', 'later']));
				decls.push([kind, func(inner, kind === 'run' ? 0.1 : 0.35)]);
				if (kind === 'derived') inner++;
			}
			const kids = nodes(depth + 1, inner);
			return ['comp', decls, kids];
		}
		const id = n++;
		/** @type {{ onerror?: Prop, failed?: Prop, pending?: Prop }} */
		const as = {};
		if (r() < 0.6) as.onerror = prop(`h${id}`);
		const attribute = r() < 0.35;
		if (attribute) as.failed = prop(`s${id}`);
		if (r() < 0.1) as.pending = pick(/** @type {Prop[]} */ (['null', 'junk']));
		const kids = nodes(depth + 1, scope);
		if (r() < 0.35) kids.splice(Math.floor(r() * (kids.length + 1)), 0, snip('failed', lit(`failed${id} `), ['err'], ...(depth < 3 && r() < 0.3 ? nodes(depth + 2, scope) : [])));
		if (r() < 0.15) kids.push(snip('pending', text(func(scope, 1))));
		return bnd(as, kids, attribute ? [snip(`s${id}`, lit(`attr${id} `), ['err'])] : []);
	});
	const template = nodes(0, 0);
	const env = () => Array.from({ length: 3 }, () => pick(['0', '0', '1', '2'])).join('');
	/** @type {Op[]} */
	const ops = Array.from({ length: 5 }, () => (r() < 0.2 ? ['click', Math.floor(r() * 2)] : ['set', env()]));
	return {
		name: `random-${seed}`, spec: [NESTED, UPDATE, NONE, CONTENT, OUTSIDE, EFFECT, ABLE], what: `a random component with boundaries (seed ${seed})`,
		template, env: r() < 0.6 ? '000' : env(), ops, falsy: pick(['false', '0', "''"]), blocks: /** @type {Case['blocks']} */ (process.env.PKG_BLOCKS)
	};
}
if (process.env.PKG_FUZZ) {
	cases.length = 0;
	const [first, count] = process.env.PKG_FUZZ.split(',').map(Number);
	for (let i = 0; i < count; i++) add(random(first + i));
} else for (const seed of [1]) add(random(seed));

// ---- the model ----------------------------------------------------------------------------------
/** @param {string} s */
const values = (s) => [...s];
/** @param {Case} x @param {Op[]} ops */
const input = (x, ops) => ({
	template: x.template, env: values(x.env ?? ''), async: !!x.async,
	ops: ops.map(([k, v]) => [k, typeof v === 'string' ? values(v) : v]),
	...(x.server ? { server: true, ...(x.server.transform === null ? {} : { transform: x.server.transform }) } : {})
});
/** @param {any} i */
const model = (i) => JSON.parse(execFileSync(BIN, ['boundary'], { input: JSON.stringify(i), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** The lists after the mount and after each operation. A random run ends where the model ends. @param {Case} x */
function run(x) {
	let ops = x.ops ?? [];
	/** @type {any} */
	let steps;
	if (x.name.startsWith('random')) {
		// a prefix of the operations, without those that do not exist
		/** @type {Op[]} */
		const done = [];
		for (const op of [null, ...ops]) {
			let next;
			try {
				next = JSON.parse(execFileSync(BIN, ['boundary'], { input: JSON.stringify(input(x, op ? [...done, op] : done)), encoding: 'utf8', stdio: ['pipe', 'pipe', 'ignore'] }));
			} catch {
				continue;
			}
			if (op) done.push(op);
			steps = next.steps;
			if (!['ok', 'reported'].includes(steps.at(-1).out)) break;
		}
		ops = done;
	} else steps = model(input(x, ops)).steps;
	/** @type {number[]} */
	const seen = [];
	/** @param {any[]} nodes @returns {string} */
	const dump = (nodes) => nodes.map((n) => {
		if (typeof n === 'string') return n;
		if (!seen.includes(n.id)) seen.push(n.id);
		return `<${n.tag}#${seen.indexOf(n.id) + 1}>${dump(n.kids)}</${n.tag}>`;
	}).join('');
	const NAMES = /** @type {Record<string, string>} */ ({ mount: 'mount threw', flush: 'flush threw', reported: 'uncaught' });
	const lists = steps.map((/** @type {any} */ s) => {
		if (s.out === 'stuck') throw new Error(`${x.name}: out of fuel`);
		const log = s.out === 'ok' ? s.log : s.out === 'reported' ? [...s.log, `${NAMES[s.out]} ${s.x}`] : [...s.log, `${NAMES[s.out]} ${s.x}`];
		return [...log, dump(s.dom)];
	});
	const taken = steps.some((/** @type {any} */ s) => s.events.some((/** @type {string} */ e) => e.includes('Kind.derived')));
	return { ops, lists, outs: steps.map((/** @type {any} */ s) => s.out), taken };
}

// ---- the Svelte program -------------------------------------------------------------------------
/** A string literal. @param {string} s */
const str = (s) => `'${s.replaceAll('\\', '\\\\').replaceAll("'", "\\'")}'`;
const NAMES = 'abc';

/** The files of a program. @param {Case} x */
function program(x) {
	/** @type {Map<string, string>} */
	const files = new Map();
	let count = 0;
	/** @param {Prop} p @param {boolean} handler @returns {string} */
	const prop = (p, handler) => {
		if (Array.isArray(p)) return `source.${NAMES[p[0]]} === ${str(p[1])} ? ${prop(p[2], handler)} : ${prop(p[3], handler)}`;
		if (typeof p === 'object') return handler ? `handler(${str(p.fn)})` : p.fn;
		return p === 'null' ? (handler ? 'null' : 'undefined') : p === 'falsy' ? x.falsy ?? 'false' : "'junk'";
	};
	/** A component file. @param {string} file @param {Decl[]} decls @param {Node[]} kids @param {number} depth the number of deriveds around it */
	const component = (file, decls, kids, depth) => {
		/** The deriveds in scope, the last one first, as functions. @type {string[]} */
		const scope = Array.from({ length: depth }, (_, i) => `up[${i}]`);
		/** @param {Fn} fn */
		const call = (fn) => `f(${[str(fn.label), fn.boom || fn.is !== undefined ? `{ ${[fn.boom ? `boom: [${fn.boom.map((b) => (typeof b === 'string' ? str(b) : b)).join(', ')}]` : '', fn.is !== undefined ? `is: ${str(fn.is)}` : ''].filter(Boolean).join(', ')} }` : '{}', ...fn.reads.map(([k, i]) => (k === 's' ? `() => source.${NAMES[i]}` : scope[i]))].join(', ')})`;
		/** @type {string[]} */
		const imports = [];
		/** @param {Node[]} ns @param {string} ev what `err` shows @returns {string} */
		const markup = (ns, ev) => ns.map((n) => {
			switch (n[0]) {
				case 'lit': return n[1];
				case 'err': return ev && `{${ev}}`;
				case 'wait': return '{await never}';
				// a block around each expression, so that each is an effect of its own
				case 'text': return `{#if true}{${x.blocks === 'each' ? '@html ' : ''}${call(n[1])}}{/if}`;
				case 'el': return `<${n[1]}${n[2] ? ` data-code onclick={() => log(${call(n[2])})}` : ''}>${markup(n[3], ev)}</${n[1]}>`;
				case 'if': if (x.blocks === 'each') return `{#each ${call(n[1])} ? [0] : [] as _}${markup(n[2], ev)}${n[3].length ? `{:else}${markup(n[3], ev)}` : ''}{/each}`;
					if (x.blocks && JSON.stringify(n[2]) === JSON.stringify(n[3])) return `{#key ${call(n[1])}}${markup(n[2], ev)}{/key}`;
					if (x.blocks && n[2].length === 1 && n[2][0][0] === 'el' && !n[2][0][2] && !n[3].length) return `<svelte:element this={${call(n[1])} ? '${n[2][0][1]}' : null}>${markup(n[2][0][3], ev)}</svelte:element>`;
					return `{#if ${call(n[1])}}${markup(n[2], ev)}${n[3].length ? `{:else}${markup(n[3], ev)}` : ''}{/if}`;
				case 'comp': {
					const name = `C${++count}`;
					imports.push(name);
					component(name, n[1], n[2], scope.length);
					return `<${name}${scope.length ? ` up={[${scope.join(', ')}]}` : ''}${ev ? ` ev={${ev}}` : ''} />`;
				}
				case 'snip': return n[1] === 'pending' || n[1] === 'other' ? `{#snippet ${n[1]}()}${markup(n[2], ev)}{/snippet}` : `{#snippet ${n[1]}(error)}${markup(n[2], 'str(error)')}{/snippet}`;
				case 'bnd': return `${markup(n[2], ev)}<svelte:boundary${Object.entries(n[1]).map(([k, p]) => ` ${k}={${prop(p, k === 'onerror')}}`).join('')}>${markup(n[3], ev)}</svelte:boundary>`;
			}
		}).join('');
		const lines = decls.map(([kind, fn], i) => {
			const c = call(fn);
			switch (kind) {
				case 'derived':
					scope.unshift(`() => d${i}`);
					return `const d${i} = $derived(${c});`;
				case 'run': return `log(${c});`;
				case 'pre': return `$effect.pre(() => log(${c}));`;
				case 'effect': return `$effect(() => log(${c}));`;
				case 'later': return `later(() => log(${c}));`;
			}
		});
		const body = markup(kids, file === 'App' ? '' : 'ev');
		const all = `${lines.join('\n')}${body}`;
		const lib = ['f', 'handler', 'later', 'log', 'never', 'source', 'str'].filter((w) => new RegExp(`(?<![\\w.'])${w}(?=[(.}])`).test(all));
		const script = [
			...(lib.length ? [`import { ${lib.join(', ')} } from './lib.svelte.js';`] : []), ...imports.map((i) => `import ${i} from './${i}.svelte';`),
			...(file === 'App' ? [] : ['let { up, ev } = $props();']), ...lines
		];
		files.set(`${file}.svelte`, `<script>\n${script.map((l) => `\t${l}\n`).join('')}</script>\n\n${body}\n`);
	};
	component('App', [], x.template, 0);
	return files;
}

/** @param {Case} x */
const lib = (x) => `// Generated by tools/lean-packages/16-special-elements-11.js. Do not edit: regenerate.
/** The state. */
export const source = $state({ ${values(x.env ?? '').map((v, i) => `${NAMES[i]}: ${str(v)}`).join(', ')} });

const exception = (name) => Object.assign(new Error(name), { name, code: 'spec_user_error' });

/** Reads signals in order; throws if the k-th value is a given one (or after the reads); returns the values, or whether the last one is \`is\`. */
export function f(label, { boom, is }, ...reads) {
	const values = [];
	for (const read of reads) {
		const value = read();
		if (value === undefined) return; // of a derived whose exception a boundary took: Annex E
		if (boom?.length === 3 && boom[0] === values.length && boom[1] === value) throw exception(boom[2]);
		values.push(value);
	}
	if (boom?.length === 1) throw exception(boom[0]);
	return is === undefined ? \`\${label}:\${values.join(',')}\` : values.at(-1) === is ? '1' : '';
}

export const str = (error) => (error instanceof Error ? error.name : error);
export const never = new Promise(() => {});

let calls = [];
export const log = (value) => void (value !== undefined && calls.push(\`ran \${value}\`));
export const threw = (where, error) => void calls.push(\`\${where} \${str(error)}\`);
export const handler = (name) => (error) => void calls.push(\`\${name} \${str(error)}\`);

/** The callbacks given to timers. */
export const timers = [];
export const later = (callback) => void timers.push(callback);

/** The number of an element: its place in the order in which this function gets the elements. */
const ids = new Map();
function id(element) {
	if (!ids.has(element)) ids.set(element, ids.size + 1);
	return ids.get(element);
}
const dump = (parent) =>
	[...parent.childNodes].map((n) => (n instanceof Text ? n.data : n instanceof Element ? \`<\${n.localName}#\${id(n)}>\${dump(n)}</\${n.localName}>\` : '')).join('');

/** What happened since the last call, and the document. */
export function take(target) {
	const result = [...calls, dump(target)];
	calls = [];
	return result;
}
`;

const MAIN = `<script>
	import { flushSync, mount } from 'svelte';
	import App from './App.svelte';
	import { source, take, threw, timers } from './lib.svelte.js';

	let target;

	/** Calls a function; an exception is logged. */
	function attempt(where, fn) {
		try {
			fn();
		} catch (error) {
			threw(where, error);
		}
	}
	/** Performs an operation in a flush, and returns what happened. */
	function perform(where, fn) {
		attempt('flush threw', () => flushSync(() => attempt(where, fn)));
		return take(target);
	}

	export const start = () => perform('mount threw', () => void mount(App, { target }));
	export const set = (values) => perform('set threw', () => void Object.assign(source, values));
	export const timer = (k) => perform('uncaught', timers[k]);
	/** An exception of an event handler is reported to the window. */
	export function click(k) {
		const uncaught = (event) => threw('uncaught', event.error);
		window.addEventListener('error', uncaught);
		try {
			return perform('click threw', () => target.querySelectorAll('[data-code]')[k].click());
		} finally {
			window.removeEventListener('error', uncaught);
		}
	}
</script>

<div bind:this={target}></div>
`;
/** @param {string | null} t */
const SERVER = (t) => `<script>
	import { render } from 'svelte/server';
	import App from './App.svelte';

	const { body } = render(App${t === null ? '' : `, { transformError: (error) => ${str(t)} + error.name }`});
</script>

{@html body}
`;

/** @param {string} head @param {string[]} items @param {string} label */
function equal(head, items, label) {
	const one = `assert.deepEqual(${head}, [${items.map(str).join(', ')}], ${str(label)});`;
	return one.length < 150 ? [one] : [`assert.deepEqual(${head}, [`, ...items.map((s, j) => `\t${str(s)}${j < items.length - 1 ? ',' : ''}`), `], ${str(label)});`];
}

// ---- output -------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
for (const x of cases) {
	/** @type {string[]} */
	const fields = [];
	/** @type {string[]} */
	const body = [];
	if (x.server) {
		const out = model(input(x, []));
		if (out.threw) throw new Error(`${x.name}: ${out.threw}`);
		const html = (/** @type {any[]} */ ns) => ns.map((/** @type {any} */ n) => (typeof n === 'string' ? n : `<${n.tag}>${html(n.kids)}</${n.tag}>`)).join('');
		fields.push("kind: 'ssr'", `html: ${str(html(out.nodes))}`);
		files.set(`${x.name}/main.svelte`, SERVER(x.server.transform));
	} else {
		const { ops, lists, outs, taken } = run(x);
		const last = outs.at(-1);
		if (outs.slice(0, -1).some((/** @type {string} */ o) => !['ok', 'reported'].includes(o))) throw new Error(`${x.name}: ${outs}`);
		if (x.name.startsWith('uncaught') !== (last === 'mount' || last === 'flush') && x.name !== 'outside-no-boundary-checked' && !x.name.startsWith('random')) throw new Error(`${x.name}: ${outs}`);
		fields.push("kind: 'runtime'", "modes: ['client']");
		// state of the reference that the exception leaves behind, and that later tests of the same process would see
		const left = last === 'mount' || last === 'flush' ? 'an exception that leaves a flush leaves a batch of the reference linked'
			: x.blocks === 'element' ? 'an exception in a svelte:element breaks later animations in the reference (sec-annex-f-animate-after-element-throw)' : null;
		if (left) fields.push(`// ${left}\n\tisolate: true`);
		// the harness records an exception that is reported to the window
		if (ops.some(([k], i) => k === 'click' && outs[i + 1] === 'reported')) fields.push("runtimeError: 'spec_user_error'");
		if (x.async) fields.push('compileOptions: { experimental: { async: true } }');
		body.push(...equal('instance.start()', lists[0], 'mount'));
		ops.forEach(([k, v], i) => {
			const arg = typeof v === 'string' ? `{ ${values(v).map((w, j) => `${NAMES[j]}: ${str(w)}`).join(', ')} }` : v;
			body.push(...equal(`instance.${k}(${arg})`, lists[i + 1], `${i + 1}: ${k} ${v}`));
		});
		if (taken) body.push('// a reaction that a boundary destroyed while it ran can read a derived that is inert: not compared', "assert.ok(warnings.every((code) => code === 'derived_inert'));", 'warnings.length = 0;');
		files.set(`${x.name}/main.svelte`, MAIN);
	}
	files.set(`${x.name}/lib.svelte.js`, lib(x));
	for (const [n, s] of program(x)) files.set(`${x.name}/${n}`, s);
	files.set(`${x.name}/test.js`, `// Generated by tools/lean-packages/16-special-elements-11.js from the Lean model. Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: [${x.spec.map(str).join(', ')}],
	description: ${str(x.what)},
	${fields.join(',\n\t')}${body.length ? `,\n\ttest({ instance, assert${body.some((l) => l.includes('warnings')) ? ', warnings' : ''} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}` : ''}
});
`);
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
