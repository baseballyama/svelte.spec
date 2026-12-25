#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-pkg-19-custom-elements-05 from the Lean
// model of formal/lean/SvelteElements/Pkg19CustomElements05*.lean: the object of an instance of a
// custom element component (accessors, effects, exports) and component events (Annex D.12).
//
//   node tools/lean-packages/19-custom-elements-05.js [--check] [--model "<command>"]
//
// Three kinds of tests:
// - `mount-*`: the component is mounted (and hydrated) as an ordinary component, and the program works
//   on the object that `mount` returns;
// - `host-*`: the component is hosted by a custom element, and the program works on the element;
// - `events-*`: listeners on hosts and on their ancestors, component events and DOM events.
// After every step a test compares the properties, what the DOM of the instance shows and which effects
// have run with which values. The scenarios of `DIRECTED` and `EVENTS` each aim at some requirements;
// the others are random. `--model` is a shell command that reads the JSON input on stdin (default:
// formal/lean/.lake/build/bin/svelte-model elements-pkg-19-custom-elements-05).

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const KEY = '19-custom-elements-05';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const outDir = path.join(root, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
const modelArg = args.indexOf('--model');
const model =
	modelArg >= 0
		? args[modelArg + 1]
		: path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' elements-pkg-' + KEY;
const RANDOM_MOUNT = 7;
const RANDOM_HOST = 7;

/** mulberry32 */
function rngOf(s) {
	let a = s >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		chance: (p) => next() < p
	};
}

/** A value code of the model (`Val.ofCode`) as JavaScript source. */
function jsOf(code) {
	if (code === 'u') return 'undefined';
	if (code === 'n') return 'null';
	if (code === 'true' || code === 'false' || code === 'NaN') return code;
	if (code.startsWith('i:')) return code.slice(2);
	if (code.startsWith('s:')) return JSON.stringify(code.slice(2));
	if (code.startsWith('a:')) return '[' + code.slice(2) + ']';
	throw new Error('bad code ' + code);
}

const attr = (name, value) => ({ op: 'setAttr', name, value });
/** `obj[name] = value` on the object of the instance, `element[name] = value`, an assignment of the
 *  component to a prop and to an exported variable, a write to the state proxy passed as props. */
const [obj, elem, assign, setExport, record] = ['obj', 'elem', 'assign', 'export', 'record'].map(
	(op) => (name, value) => ({ op, name, value })
);
const [connect, disconnect, micro, settle, flush] = ['connect', 'disconnect', 'micro', 'settle', 'flush'].map((op) => ({ op }));
/** A change of the state variable that is the fallback expression of the prop `name` (`varies`). */
const fallback = (name, value) => ({ op: 'fallback', name, value });
/** An effect that reads these props; `pre`: `$effect.pre`, or a reactive statement in legacy mode. */
const effect = (...reads) => ({ reads, eager: false });
const pre = (...reads) => ({ reads, eager: true });

/* ------------------------------------------------------------------ directed scenarios */

const SYNC = ['ce.compile.accessor-sync', 'ce.compile.accessors'];

/**
 * `mount`: mounted, without a host. `mount.late`: the test calls `mount` itself, so that the program
 * starts before the first flush; otherwise the harness mounts or hydrates the component, and flushes.
 * `mount.stateful` (with `late`): the props are a state proxy, which `record` writes.
 * `fixed`: the component does not assign its props. `varies` (of a prop): its fallback expression is a
 * state variable with the initial value `fallback`.
 */
const DIRECTED = [
	{
		// every kind of prop, and effects that read one prop, two props or none
		name: 'mount-accessors',
		spec: [...SYNC, 'ce.compile.accessor-fallback'],
		mount: { props: [['b', 's:p'], ['d', 'u']] },
		declared: [
			{ name: 'a', fallback: 'i:1' },
			{ name: 'b', fallback: 's:f' },
			{ name: 'c' },
			{ name: 'd', fallback: 'i:4', bindable: true }
		],
		effects: [effect('a'), effect('b', 'c'), pre('a', 'd'), effect()],
		steps: [
			flush,
			obj('a', 'i:2'),
			obj('a', 'i:2'),
			obj('c', 's:x'),
			obj('b', 'n'),
			obj('a', 'u'),
			obj('b', 'u'),
			obj('c', 'u'),
			obj('d', 'i:5'),
			obj('d', 'u'),
			obj('d', 'a:1,2'),
			obj('a', 'NaN'),
			obj('a', 'NaN')
		]
	},
	{
		// the accessor flushes what the component has assigned before
		name: 'mount-flushes-pending',
		spec: SYNC,
		mount: { props: [['a', 'i:1']] },
		declared: [{ name: 'a' }, { name: 'b', fallback: 'i:0' }],
		effects: [effect('a'), effect('b')],
		steps: [flush, assign('a', 'i:2'), obj('b', 'i:0'), assign('a', 'i:3'), assign('b', 'i:3'), obj('a', 'i:4')]
	},
	{
		// a component that never assigns its props
		name: 'mount-fixed-props',
		spec: [...SYNC, 'ce.compile.accessor-fallback'],
		mount: { props: [['a', 'i:1'], ['b', 'i:1']] },
		fixed: true,
		declared: [{ name: 'a', fallback: 's:f' }, { name: 'b' }],
		effects: [effect('a', 'b')],
		steps: [flush, obj('a', 'i:2'), obj('a', 'u'), obj('b', 'u'), obj('b', 'n')]
	},
	{
		// an assignment before the first flush: the effects run for the first time during it
		name: 'mount-before-first-flush',
		spec: SYNC,
		mount: { late: true, props: [['a', 'i:1']] },
		declared: [{ name: 'a' }, { name: 'b', fallback: 'i:0' }],
		effects: [effect('a'), pre('a'), effect('b')],
		steps: [obj('a', 'i:2'), obj('b', 'i:1'), flush]
	},
	{
		// bindable props of a state proxy are written through; the others are local until the parent
		// changes them
		name: 'mount-state-props',
		spec: [...SYNC, 'ce.compile.accessor-fallback'],
		mount: { stateful: true, late: true, props: [['a', 'i:1'], ['b', 'i:1']] },
		declared: [{ name: 'a', fallback: 'i:7' }, { name: 'b', fallback: 'i:8', bindable: true }, { name: 'c', fallback: 'i:9', bindable: true }],
		effects: [effect('a'), effect('b'), effect('b', 'c')],
		steps: [
			flush,
			obj('a', 'i:2'),
			obj('b', 'i:2'),
			obj('c', 'i:2'),
			record('a', 'i:3'),
			record('b', 'i:3'),
			obj('b', 'i:4'),
			obj('a', 'u'),
			obj('b', 'u'),
			record('a', 'i:5'),
			flush
		]
	},
	{
		// fallback expressions that read a state variable: a prop that uses its fallback changes with it
		name: 'mount-fallback-changes',
		spec: ['ce.compile.accessors', 'ce.compile.accessor-sync', 'props.fallback.reactive'],
		mount: { props: [['c', 'i:3']] },
		declared: [
			{ name: 'a', fallback: 'i:1', varies: true },
			{ name: 'b', fallback: 'i:2', bindable: true, varies: true },
			{ name: 'c', fallback: 'i:0', varies: true }
		],
		effects: [effect('a'), effect('b', 'c')],
		steps: [
			flush,
			fallback('a', 'i:4'),
			flush,
			fallback('a', 'i:4'),
			// not used
			fallback('c', 'i:5'),
			flush,
			fallback('b', 'i:6'),
			// the accessor of another prop flushes the change
			obj('c', 'i:7'),
			fallback('c', 'i:8'),
			obj('a', 'i:9'),
			flush
		]
	},
	{
		// undefined gives the value of the fallback expression at that time. The reference puts the
		// expression in the setter without the transformation of reads (expected failure, Annex F)
		name: 'defect-accessor-fallback-expression',
		spec: ['ce.compile.accessor-fallback'],
		mount: { props: [['a', 'i:3'], ['b', 'i:3']] },
		declared: [
			{ name: 'a', fallback: 'i:1', varies: true },
			{ name: 'b', fallback: 'i:2', bindable: true, varies: true }
		],
		effects: [effect('a', 'b')],
		steps: [flush, obj('a', 'u'), fallback('b', 'i:4'), obj('b', 'u'), obj('a', 'i:5'), fallback('a', 'i:6'), obj('a', 'u')]
	},
	{
		name: 'mount-legacy',
		spec: [...SYNC, 'ce.compile.accessor-legacy-undefined'],
		legacy: true,
		mount: { props: [['b', 'i:2']] },
		declared: [{ name: 'a', fallback: 'i:1' }, { name: 'b', fallback: 's:f' }, { name: 'c' }],
		effects: [pre('a'), pre('b', 'c')],
		steps: [
			flush,
			obj('a', 'u'),
			obj('b', 'u'),
			obj('b', 'u'),
			obj('a', 'i:1'),
			assign('a', 'u'),
			obj('c', 'NaN'),
			obj('c', 'NaN'),
			obj('b', 'n')
		]
	},
	{
		// the same with a state proxy as props, whose sources a legacy component writes
		name: 'mount-legacy-state-props',
		spec: [...SYNC, 'ce.compile.accessor-legacy-undefined'],
		legacy: true,
		mount: { stateful: true, late: true, props: [['a', 'i:2']] },
		declared: [{ name: 'a', fallback: 'i:1' }, { name: 'b', fallback: 'i:3' }],
		effects: [pre('a'), pre('b')],
		steps: [flush, obj('a', 'u'), obj('b', 'u'), record('a', 'i:4'), flush, obj('a', 'i:5')]
	},
	{
		// near miss: no accessors without `customElement`; the exports are still there
		name: 'mount-ordinary',
		spec: ['ce.compile.accessors'],
		ordinary: true,
		mount: { props: [['a', 'i:1']] },
		declared: [{ name: 'a' }, { name: 'b', fallback: 'i:0' }],
		exports: [{ name: 'total', init: 'i:5', settable: true }],
		effects: [effect('a', 'b')],
		steps: [flush, assign('a', 'i:2'), flush, setExport('total', 'i:6')]
	},
	{
		// exports next to the accessors
		name: 'mount-exports',
		spec: ['ce.compile.accessors'],
		mount: { props: [['a', 'i:1']] },
		declared: [{ name: 'a' }],
		exports: [{ name: 'total', init: 'i:5', settable: true }, { name: 'same', prop: 'a' }, { name: 'label', init: 's:l' }],
		effects: [effect('a')],
		steps: [flush, setExport('total', 'i:6'), obj('total', 'i:7'), obj('a', 'i:2'), assign('a', 'i:3'), flush]
	},
	{
		name: 'host-set-sync',
		spec: ['ce.prop.set-sync', 'ce.compile.accessor-sync', 'ce.compile.accessor-fallback'],
		config: [{ name: 'n', type: 'Number' }, { name: 'on', type: 'Boolean' }, { name: 'r', reflect: true }, { name: 'extra' }],
		declared: [{ name: 'n', fallback: 'i:3' }, { name: 'on', fallback: 'true' }, { name: 'r', fallback: 's:f' }, { name: 'p', bindable: true }],
		effects: [effect('n'), effect('on', 'r'), pre('p'), effect('p', 'n')],
		steps: [
			elem('p', 'i:0'),
			connect,
			micro,
			// before the first flush of the instance
			elem('n', 's:4'),
			settle,
			elem('n', 'u'),
			// ConvertHostValue makes undefined false, so the fallback is not used
			elem('on', 'u'),
			elem('on', 's:'),
			elem('r', 'i:1'),
			elem('r', 'u'),
			elem('p', 'i:1'),
			elem('p', 'i:1'),
			// a pending change of another prop, by the component and by an attribute
			assign('r', 's:q'),
			attr('n', '8'),
			elem('p', 'u'),
			// a prop that is not declared does not flush
			assign('n', 'i:9'),
			elem('extra', 'i:1'),
			settle
		]
	},
	{
		name: 'host-set-sync-legacy',
		spec: ['ce.prop.set-sync', 'ce.compile.accessor-sync', 'ce.compile.accessor-legacy-undefined'],
		legacy: true,
		config: [{ name: 'n', type: 'Number' }],
		declared: [{ name: 'n', fallback: 'i:3' }, { name: 'm', fallback: 'i:4' }],
		effects: [pre('n'), pre('n', 'm')],
		steps: [
			attr('n', '1'),
			connect,
			settle,
			elem('n', 'i:2'),
			elem('n', 'u'),
			elem('m', 'u'),
			assign('m', 'i:5'),
			elem('n', 'i:3'),
			disconnect,
			settle,
			elem('n', 'i:6'),
			connect,
			settle,
			elem('n', 'i:7')
		]
	},
	{
		name: 'host-exports',
		spec: ['ce.class.exports'],
		config: [],
		declared: [{ name: 'a', fallback: 'i:1' }],
		exports: [{ name: 'total', init: 'i:5', settable: true }, { name: 'same', prop: 'a' }, { name: 'label', init: 's:l' }],
		effects: [effect('a')],
		steps: [
			elem('total', 'i:1'),
			connect,
			micro,
			settle,
			setExport('total', 'i:6'),
			elem('total', 'i:7'),
			elem('same', 'i:7'),
			elem('label', 's:m'),
			elem('a', 'i:2'),
			assign('a', 'i:3'),
			settle,
			disconnect,
			settle,
			elem('total', 'i:8'),
			connect,
			settle,
			setExport('total', 'n')
		]
	},
	{
		name: 'host-exports-legacy',
		spec: ['ce.class.exports'],
		legacy: true,
		config: [],
		declared: [{ name: 'a', fallback: 'i:1' }],
		exports: [{ name: 'label', init: 's:l' }],
		effects: [],
		steps: [connect, settle, elem('label', 's:m'), elem('a', 'i:2'), disconnect, settle]
	}
];

/* ------------------------------------------------------------------ random scenarios */

const NAMES = ['a', 'b', 'c'];
const VALUES = ['u', 'u', 'n', 'i:0', 'i:1', 'i:1', 's:', 's:q', 'true', 'NaN', 'a:1'];
const FALLBACKS = [undefined, 'i:1', 's:f', 'n'];

function genScenario(rng, host) {
	const legacy = rng.chance(0.4);
	const declared = NAMES.slice(0, rng.int(2, 3)).map((name) => ({ name, fallback: rng.pick(FALLBACKS), bindable: !legacy && rng.chance(0.35) }));
	const name = () => rng.pick(declared).name;
	const effects = Array.from({ length: rng.int(2, 3) }, () => ({
		reads: declared.map((d) => d.name).filter(() => rng.chance(0.6)),
		eager: legacy || rng.chance(0.3)
	})).filter((e) => e.reads.length);
	const exports = legacy ? [] : [{ name: 'total', init: 'i:5', settable: true }, { name: 'same', prop: 'a' }];
	const base = { legacy, declared, effects, exports };
	if (!host) {
		// a state proxy: no NaN and no arrays, which it compares and proxies in its own way; the parent does
		// not write undefined, after which the value of a prop with a simple fallback is implementation-defined
		const stateful = rng.chance(0.4);
		const value = () => rng.pick(stateful ? VALUES.filter((v) => v !== 'NaN' && !v.startsWith('a:')) : VALUES);
		const steps = [flush];
		for (let i = rng.int(9, 12); i > 0; i--) {
			const k = rng.int(0, 9);
			steps.push(
				k < 5 ? obj(name(), value())
				: k < 7 ? assign(name(), value())
				: k < 8 && stateful ? record(name(), rng.pick(['n', 'i:0', 'i:1', 's:q', 'true']))
				: k < 9 && !legacy ? setExport('total', value())
				: flush
			);
		}
		const props = declared.filter(() => rng.chance(0.5)).map((d) => [d.name, value()]);
		return { ...base, mount: { stateful, late: stateful, props }, steps };
	}
	const config = declared.filter(() => rng.chance(0.6)).map((d) => ({ name: d.name, type: rng.pick(['Number', 'Boolean', undefined]), reflect: rng.chance(0.4) }));
	const steps = [elem(name(), rng.pick(VALUES)), connect, rng.chance(0.4) ? micro : settle];
	let connected = true;
	for (let i = rng.int(10, 13); i > 0; i--) {
		const k = rng.int(0, 11);
		if (k < 5) steps.push(elem(name(), rng.pick(VALUES)));
		else if (k < 7 && connected) steps.push(assign(name(), rng.pick(VALUES)));
		else if (k < 8) steps.push(attr(name(), rng.pick(['1', '', 'x'])));
		else if (k < 9 && connected && !legacy) steps.push(setExport('total', rng.pick(VALUES)));
		else if (k < 11) steps.push(rng.pick([flush, settle]));
		else {
			steps.push(connected ? disconnect : connect, settle);
			connected = !connected;
		}
	}
	return { ...base, config, steps };
}

/* ------------------------------------------------------------------ component events */

const on = (node, type, listener) => ({ op: 'add', node, type, listener });
const off = (node, type, listener) => ({ op: 'remove', node, type, listener });
const create = (node) => ({ op: 'create', node });
const destroy = (node) => ({ op: 'destroy', node });
const fire = (node, type, detail) => ({ op: 'component', node, type, detail });
const dom = (node, type, detail, bubbles) => ({ op: 'dom', node, type, detail, bubbles });

/** The nodes 0 (`div`) > 1 (host) > 2 (`p`) > 3 (host), and 4 (host) in 0. A host is connected by its
 *  `create`. Which listeners an instance after the first one calls is implementation-defined for those
 *  added before the earlier one was destroyed; the programs have none of them.
 *  Every instance dispatches the events of `CREATION`: the first one while its script runs, when the host
 *  has no instance yet (`dispatcher_no_instance`), the second one in `onMount`, after the creation. */
const CREATION = [['script', 's:during'], ['mounted', 's:after']];
const NODES = [
	{ path: [0] },
	{ host: true, path: [1, 0] },
	{ path: [2, 1, 0] },
	{ host: true, path: [3, 2, 1, 0] },
	{ host: true, path: [4, 0] }
];
const EVENTS = [
	{
		// listeners of the host before and after the creation, and of every ancestor, one of them a host
		name: 'events-listeners',
		spec: ['ce.event.dispatcher', 'ce.event.dispatcher-not-dom'],
		steps: [
			on(0, 'x', 0),
			on(1, 'x', 1),
			on(2, 'x', 2),
			on(3, 'x', 3),
			on(3, 'y', 4),
			// dispatched by the script of the instance, and when it is mounted
			on(3, 'script', 7),
			on(3, 'mounted', 8),
			on(1, 'mounted', 9),
			create(1),
			create(3),
			fire(3, 'x', 'i:1'),
			on(3, 'x', 5),
			on(3, 'click', 6),
			fire(3, 'x', 's:d'),
			fire(3, 'y', 'n'),
			fire(3, 'z', 'i:1'),
			fire(3, 'click', 'i:2'),
			fire(1, 'x', 'a:1,2'),
			// near miss: a DOM event reaches the ancestors
			dom(3, 'x', 'i:3', true),
			dom(3, 'x', 'i:4', false),
			off(3, 'x', 5),
			fire(3, 'x', 'u')
		]
	},
	{
		// the listeners are kept per host; a listener added while a destroyed instance is replaced
		name: 'events-reconnect',
		spec: ['ce.event.dispatcher', 'ce.event.dispatcher-not-dom'],
		steps: [
			create(4),
			fire(4, 'x', 'i:0'),
			destroy(4),
			on(0, 'x', 0),
			on(4, 'x', 1),
			create(1),
			on(1, 'x', 2),
			create(4),
			on(4, 'x', 3),
			fire(4, 'x', 'i:1'),
			fire(1, 'x', 'i:2'),
			dom(4, 'x', 'i:3', true)
		]
	}
];

/* ------------------------------------------------------------------ model and files */

const run = (input) => {
	const out = JSON.parse(execSync(model, { input: JSON.stringify(input), encoding: 'utf8', shell: '/bin/sh', cwd: root }));
	if (out.error && !input.random) throw new Error(input.name + ': ' + out.error);
	return out;
};

const namesOf = (sc) => [...sc.declared.map((d) => d.name), ...(sc.exports ?? []).map((e) => e.name)];

function runInstance(sc) {
	return run({
		...sc,
		mode: 'instance',
		mount: sc.mount && { stateful: !!sc.mount.stateful, props: sc.mount.props.map(([name, value]) => ({ name, value })) },
		boolBindings: sc.declared.filter((d) => d.fallback === 'true' || d.fallback === 'false').map((d) => d.name),
		observe: namesOf(sc)
	});
}

const SHOW = `(v) => typeof v + ':' + String(v)`;
const VALUE = `(c) =>
	c === 'u' ? undefined
	: c === 'n' ? null
	: c === 'true' ? true
	: c === 'false' ? false
	: c === 'NaN' ? NaN
	: c.startsWith('i:') ? Number(c.slice(2))
	: c.startsWith('a:') ? c.slice(2).split(',').filter(Boolean).map(Number)
	: c.slice(2)`;
const header = (file) => `// Generated by tools/lean-packages/${KEY}.js from the Lean model of custom elements
// (formal/lean/SvelteElements/${file}, Annex D.12). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** The source of the component of a scenario. */
function component(sc, tag) {
	const init = (code) => (code === undefined ? '' : ' = ' + jsOf(code));
	const varying = sc.declared.filter((d) => d.varies);
	const expr = (d) => (d.varies ? d.name + '_fallback' : d.fallback ? jsOf(d.fallback) : '');
	const props = (sc.config ?? [])
		.map((c) => `${c.name}: { ${[c.reflect && 'reflect: true', c.type && `type: '${c.type}'`].filter(Boolean).join(', ')} }`.replace('{  }', '{}'))
		.join(', ');
	const parts = (names) => names.map((n) => `'${n}=' + show(${n})`).join(` + '|' + `) || `''`;
	const lines = varying.map((d) => `let ${d.name}_fallback = $state.raw(${jsOf(d.fallback)});`);
	if (sc.legacy) for (const d of sc.declared) lines.push(`export let ${d.name}${init(d.fallback)};`);
	else
		lines.push(
			`let { ${sc.declared
				.map((d) => (d.bindable ? `${d.name} = $bindable(${expr(d)})` : d.name + (d.fallback ? ' = ' + expr(d) : '')))
				.join(', ')} } = $props();`
		);
	const vars = (sc.exports ?? []).filter((e) => e.settable);
	for (const e of sc.exports ?? []) {
		if (e.prop) lines.push(`export { ${e.prop} as ${e.name} };`);
		else if (e.settable) lines.push(`let ${e.name}_value = $state.raw(${jsOf(e.init)});`, `export { ${e.name}_value as ${e.name} };`);
		else lines.push(`export const ${e.name} = ${jsOf(e.init)};`);
	}
	sc.effects.forEach((e, k) => {
		const log = `console.log('${k} ' + ${parts(e.reads)})`;
		lines.push(sc.legacy ? `$: ${log};` : `$effect${e.eager ? '.pre' : ''}(() => ${log});`);
	});
	const sets = [
		...(sc.fixed ? [] : sc.declared.map((d) => `if (name === '${d.name}') ${d.name} = value;`)),
		...varying.map((d) => `if (name === '${d.name}_fallback') ${d.name}_fallback = value;`),
		...vars.map((e) => `if (name === '${e.name}') ${e.name}_value = value;`)
	];
	if (sets.length) lines.push('export function assign(name, value) {', ...sets.map((s) => '\t' + s), '}');
	return `${tag ? `<svelte:options customElement={{ tag: '${tag}', props: { ${props} } }} />\n\n` : ''}<script module>
	const show = ${SHOW};
</script>

<script>
${lines.map((l) => '\t' + l).join('\n')}
</script>

<p>{${parts(sc.declared.map((d) => d.name))}}</p>
`;
}

const join = (pairs) => pairs.map(([k, v]) => k + '=' + v).join('|');

function instanceFiles(id, sc, out) {
	const host = !sc.mount;
	const late = !!sc.mount?.late;
	const tag = host ? 'ce-f-p1905-' + id : null;
	const expected = out.steps.map((r) => ({
		values: join(r.values),
		shown: r.shown && join(r.shown),
		runs: r.runs.map((x) => x.effect + ' ' + join(x.saw)),
		attrs: join(r.attrs)
	}));
	// the harness mounts and flushes: the first state is the one after that flush
	let steps = sc.steps;
	if (sc.mount) {
		const [first, second, ...rest] = expected;
		if (late) steps = [{ op: 'mount' }, ...steps];
		else {
			expected.splice(0, expected.length, { ...second, runs: [...first.runs, ...second.runs] }, ...rest);
			steps = [{ op: 'mount' }, ...steps.slice(1)];
		}
	}
	const reflected = host && sc.config.some((c) => c.reflect);
	const table = steps
		.map((s, i) => {
			const e = expected[i];
			const cells = [[s.op, s.name, s.value].filter((x) => x !== undefined), e.values, e.shown, e.runs];
			if (reflected) cells.push(e.attrs);
			return '\t[' + cells.map((c) => JSON.stringify(c)).join(', ') + ']';
		})
		.join(',\n');
	const names = namesOf(sc);
	const exportNames = (sc.exports ?? []).map((e) => e.name);
	const uses = (op) => steps.some((s) => s.op === op);
	const branch = {
		mount: '; // the state after mount or hydrate',
		obj: 'object[name] = value(v);',
		elem: 'Reflect.set(object, name, value(v)); // false for a property without setter',
		assign: 'object.assign?.(name, value(v));',
		export: 'object.assign?.(name, value(v));',
		fallback: "object.assign(name + '_fallback', value(v));",
		record: 'instance.write(name, value(v));',
		setAttr: 'object.setAttribute(name, v);',
		connect: 'document.body.append(object);',
		disconnect: 'object.remove();',
		micro: 'await Promise.resolve();',
		settle: 'await new Promise((r) => setTimeout(r, 0));',
		flush: 'flushSync();'
	};
	const code = Object.entries(branch)
		.filter(([op]) => uses(op))
		.map(([op, js], i) => `\t\t\t${i ? 'else ' : ''}if (op === '${op}') ${js}`)
		.join('\n');
	// the accessors of the declared props (or their absence), and the getters of the class
	const declared = JSON.stringify(sc.declared.map((d) => d.name));
	const shape = host
		? exportNames.length
			? `		// the exports are getter-only properties of the class
		for (const name of ${JSON.stringify(out.prototype.filter(([n, get, set]) => exportNames.includes(n) && get && !set).map(([n]) => n))}) {
			const descriptor = Object.getOwnPropertyDescriptor(customElements.get('${tag}').prototype, name);
			assert.equal(typeof descriptor.get, 'function', name);
			assert.equal(descriptor.set, undefined, name);
		}
`
			: ''
		: sc.declared.every((d) => out.object.some(([n, get, set, enumerable]) => n === d.name && get && set && enumerable))
			? `		for (const name of ${declared}) {
			const descriptor = Object.getOwnPropertyDescriptor(object, name);
			assert.deepEqual([typeof descriptor?.get, typeof descriptor?.set, descriptor?.enumerable], ['function', 'function', true], name);
		}
`
			: `		for (const name of ${declared}) assert.equal(Object.getOwnPropertyDescriptor(object, name), undefined, name);
`;
	const start = host
		? `const object = document.createElement('${tag}');`
		: late
			? 'const object = instance.start(target);'
			: 'const object = instance;';
	const dom = host ? `object.shadowRoot.querySelector('p')` : `target.querySelector('p')`;
	const params = ['assert', ...(host ? [] : ['target', 'instance']), ...(uses('flush') ? ['flushSync'] : []), 'logs'];
	const what = host ? 'hosted by a custom element' : late ? 'mounted by the test' : 'mounted or hydrated';
	const test = `${header('Pkg19CustomElements05.lean')}
/** The steps of the program, each with the state after it as the model computes it: the properties of
 *  the ${host ? 'element' : 'object that mount returns'}, the props that the DOM of the instance shows (null without an instance)${reflected ? ',' : ' and'}
 *  the effects that ran during the step, in order, with the values they saw${reflected ? ', and the attributes' : ''}. */
const steps = [
${table}
];

const show = ${SHOW};
const value = ${VALUE};

export default defineTest({
	spec: ${JSON.stringify(sc.spec)},
	description: ${JSON.stringify(`The accessors, effects and exports of an instance ${what} follow the model (generated from the Lean model, scenario ${id}${host ? '; client only: custom element classes exist only on the client' : late ? '; client only: the test calls mount itself' : ''})`)},
	kind: 'runtime',
	modes: ${host || late ? `['client']` : `['client', 'hydrate']`},
	compileOptions: { customElement: ${!sc.ordinary} },${!host && !late ? `\n\tprops: { ${sc.mount.props.map(([n, v]) => n + ': ' + jsOf(v)).join(', ')} },` : ''}

	${/\bawait\b/.test(code) ? 'async ' : ''}test({ ${params.join(', ')} }) {
		${start}
${shape}		for (const [i, [[op, name, v], values, shown, runs${reflected ? ', attrs' : ''}]] of steps.entries()) {
${code}
			const at = 'step ' + i + ' (' + [op, name, v].join(' ') + ')';
			// nothing has been flushed since the step
			assert.equal(${dom}?.textContent ?? null, shown, 'DOM after ' + at);
			assert.deepEqual(logs.splice(0), runs, 'effects during ' + at);
			assert.equal(${JSON.stringify(names)}.map((k) => k + '=' + show(object[k])).join('|'), values, 'properties after ' + at);${
				reflected
					? `\n\t\t\tassert.equal([...object.attributes].map((a) => a.name + '=' + a.value).sort().join('|'), attrs, 'attributes after ' + at);`
					: ''
			}
		}${host ? '\n\t\tobject.remove();' : late ? '\n\t\tinstance.stop(object);' : ''}
	}
});
`;
	const source = component(sc, tag);
	if (host) return { 'Child.svelte': source, 'main.svelte': `<script>\n\timport './Child.svelte';\n</script>\n`, 'test.js': test };
	if (!late) return { 'main.svelte': source, 'test.js': test };
	const given = `{ ${sc.mount.props.map(([n, v]) => n + ': ' + jsOf(v)).join(', ')} }`;
	const main = `<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';

	const props = ${sc.mount.stateful ? `$state(${given})` : given};
	export const start = (target) => mount(Child, { target, props });
	export const stop = (child) => unmount(child);
	export function write(name, value) {
		props[name] = value;
	}
</script>
`;
	return { 'Child.svelte': source, 'main.svelte': main, 'test.js': test };
}

/** The model runs `create` as the dispatch of the script, the creation and the dispatch of `onMount`. */
function runEvents(sc) {
	const parts = sc.steps.map((s) => (s.op === 'create' ? [fire(s.node, ...CREATION[0]), s, fire(s.node, ...CREATION[1])] : [s]));
	const { steps } = run({ name: sc.name, mode: 'events', nodes: NODES, steps: parts.flat() });
	let at = 0;
	return { steps: parts.map((p) => steps.slice(at, (at += p.length)).reduce((a, b) => (b ? [...(a ?? []), ...b] : a), null)) };
}

function eventFiles(id, sc, out) {
	const tag = 'ce-f-p1905-' + id;
	const table = sc.steps
		.map((s, i) => {
			const step = [s.op, s.node, s.type, s.listener ?? s.detail, s.bubbles].filter((x) => x !== undefined);
			const calls = out.steps[i]?.map((c) => [c.node, c.listener, c.custom, c.type, c.detail, c.bubbles, c.cancelable]);
			return '\t[' + JSON.stringify(step) + (calls ? ', ' + JSON.stringify(calls) : '') + ']';
		})
		.join(',\n');
	const child = `<svelte:options customElement="${tag}" />

<script>
	import { createEventDispatcher, onMount } from 'svelte';

	const dispatch = createEventDispatcher();
	${`dispatch('${CREATION[0][0]}', ${jsOf(CREATION[0][1])});`}
	${`onMount(() => dispatch('${CREATION[1][0]}', ${jsOf(CREATION[1][1])}));`}
	export function fire(type, detail) {
		dispatch(type, detail);
	}
</script>
`;
	const test = `${header('Pkg19CustomElements05Events.lean')}
/** The parent of each node, and whether it is a host. A host is connected by its first \`create\`. */
const nodes = ${JSON.stringify(NODES.map((n) => [n.path[1] ?? null, !!n.host]))};

/** The steps of the program: listeners are numbers. \`component\` is a component event dispatched by the
 *  instance of a host (\`create\` has those of its script and of \`onMount\`), \`dom\` a CustomEvent dispatched on a node; each with the calls that the model
 *  computes: node, listener, whether the event is a CustomEvent, its type, detail, bubbles, cancelable. */
const steps = [
${table}
];

const show = ${SHOW};
const value = ${VALUE};

export default defineTest({
	spec: ${JSON.stringify(sc.spec)},
	description: ${JSON.stringify(`Component events call the listeners of the element for their type with a CustomEvent, and no listener of an ancestor (generated from the Lean model, scenario ${id}; client only: custom element classes exist only on the client)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const elements = nodes.map(([, host]) => document.createElement(host ? '${tag}' : 'div'));
		const attach = (i) => (nodes[i][0] === null ? document.body : elements[nodes[i][0]]).append(elements[i]);
		nodes.forEach(([, host], i) => host || attach(i));
		const calls = [];
		const listeners = new Map();
		/** One function per node and listener number. */
		const listener = (node, l) => {
			const key = node + ' ' + l;
			if (!listeners.has(key)) listeners.set(key, (e) => calls.push([node, l, e instanceof CustomEvent, e.type, show(e.detail), e.bubbles, e.cancelable]));
			return listeners.get(key);
		};
		for (const [i, [[op, node, type, x, bubbles], expected]] of steps.entries()) {
			const element = elements[node];
			if (op === 'add') element.addEventListener(type, listener(node, x));
			else if (op === 'remove') element.removeEventListener(type, listener(node, x));
			else if (op === 'create') attach(node);
			else if (op === 'destroy') element.remove();
			else if (op === 'component') element.fire(type, value(x));
			else if (op === 'dom') element.dispatchEvent(new CustomEvent(type, { detail: value(x), bubbles }));
			await new Promise((r) => setTimeout(r, 0));
			assert.deepEqual(calls.splice(0), expected ?? [], 'calls during step ' + i + ' (' + [op, node, type, x].join(' ') + ')');
		}
		elements[0].remove();
	}
});
`;
	return { 'Child.svelte': child, 'main.svelte': `<script>\n\timport './Child.svelte';\n</script>\n`, 'test.js': test };
}

/** @type {Map<string, string>} */
const wanted = new Map();
let count = 0;
const add = (id, files) => {
	count++;
	for (const [f, text] of Object.entries(files)) wanted.set(path.join(id, f), text);
};
for (const sc of DIRECTED) {
	const out = runInstance(sc);
	const bad = out.steps.find((s) => s.error);
	if (bad) throw new Error(sc.name + ': ' + bad.error);
	add(sc.name, instanceFiles(sc.name, sc, out));
}
for (const host of [false, true]) {
	for (let i = 0, seed = 1; i < (host ? RANDOM_HOST : RANDOM_MOUNT); seed++) {
		const sc = genScenario(rngOf(seed * 6151 + (host ? 1 : 0)), host);
		const undef = sc.steps.some((s) => (s.op === 'obj' || s.op === 'elem') && s.value === 'u');
		sc.random = true;
		sc.spec = [
			...(host ? ['ce.prop.set-sync'] : ['ce.compile.accessors']),
			'ce.compile.accessor-sync',
			...(undef ? [sc.legacy ? 'ce.compile.accessor-legacy-undefined' : 'ce.compile.accessor-fallback'] : []),
			...(host && sc.exports.length ? ['ce.class.exports'] : [])
		];
		const out = runInstance(sc);
		// a creation that throws (props_invalid_value) ends the run
		if (out.error || out.steps.some((s) => s.error)) continue;
		const id = (host ? 'host-' : 'mount-') + String(i).padStart(2, '0');
		add(id, instanceFiles(id, sc, out));
		i++;
	}
}
for (const sc of EVENTS) add(sc.name, eventFiles(sc.name, sc, runEvents(sc)));

/** @param {string} dir @returns {string[]} */
const list = (dir) =>
	fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(dir, path.join(e.parentPath, e.name))) : [];

if (check) {
	const stale = [
		...[...wanted].filter(([f, text]) => !fs.existsSync(path.join(outDir, f)) || fs.readFileSync(path.join(outDir, f), 'utf8') !== text).map(([f]) => f),
		...list(outDir).filter((f) => !wanted.has(f))
	];
	if (stale.length) {
		console.error(`${path.relative(root, outDir)}: ${stale.length} files are not up to date:\n  ` + stale.join('\n  '));
		process.exit(1);
	}
	console.log(`${path.relative(root, outDir)}: up to date (${count} tests)`);
} else {
	fs.rmSync(outDir, { recursive: true, force: true });
	for (const [f, text] of wanted) {
		fs.mkdirSync(path.dirname(path.join(outDir, f)), { recursive: true });
		fs.writeFileSync(path.join(outDir, f), text);
	}
	console.log(`${path.relative(root, outDir)}: ${count} tests`);
}
