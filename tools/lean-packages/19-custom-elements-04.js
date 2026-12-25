#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-pkg-19-custom-elements-04 from the Lean
// model of formal/lean/SvelteElements/Pkg19CustomElements04*.lean: runs of a custom element host
// (properties, attribute changes, reflection, reconnection; Annex D.12).
//
//   node tools/lean-packages/19-custom-elements-04.js [--check] [--model "<command>"]
//
// Every test is a custom element component and a program: attribute changes, property writes,
// assignments by the component, connections, microtasks and flushes. The model gives, after every
// step, the attributes of the element, what its instance shows and its property values; a property
// of an element without instance, or of a prop that is not declared, comes from the log of stored
// values (`runL`). The scenarios in `DIRECTED` each aim at some requirements; the others are random.
// `--model` is a shell command that reads the JSON input on stdin (default:
// formal/lean/.lake/build/bin/svelte-model elements-pkg-19-custom-elements-04).

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const KEY = '19-custom-elements-04';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const outDir = path.join(root, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
const modelArg = args.indexOf('--model');
const model =
	modelArg >= 0
		? args[modelArg + 1]
		: path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' elements-pkg-' + KEY;
const RANDOM_TESTS = 16;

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
		next,
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		chance: (p) => next() < p,
		shuffle: (xs) => {
			const a = [...xs];
			for (let i = a.length - 1; i > 0; i--) {
				const j = Math.floor(next() * (i + 1));
				[a[i], a[j]] = [a[j], a[i]];
			}
			return a;
		}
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
const removeAttr = (name) => ({ op: 'removeAttr', name });
const prop = (name, value) => ({ op: 'setProp', name, value });
const assign = (name, value) => ({ op: 'assign', name, value });
const [connect, disconnect, move, settle, flush] = ['connect', 'disconnect', 'move', 'settle', 'flush'].map((op) => ({ op }));
/** The creation microtask alone; `slot`: the element has a child for the default slot. */
const create = (slot = false) => ({ op: 'create', slot });
/** A property set before the class of the element is defined (`upgrade` scenarios). */
const own = (name, value) => ({ op: 'own', name, value });
/** `customElements.define`, and the removal of the children of the element: the model has no step for
 *  them (the attributes and own properties set before are then those of the upgraded element). */
const [define, empty] = [{ op: 'define' }, { op: 'empty' }];
/** Every value of `codes`, assigned by the component to `name` and flushed. */
const assignAll = (name, codes) => codes.flatMap((c) => [assign(name, c), flush]);

/* ------------------------------------------------------------------ directed scenarios */

/** @type {Array<{ name: string, spec: string[], legacy?: boolean, config: any[], declared: any[], steps: any[], upgrade?: boolean, slot?: boolean }>} */
const DIRECTED = [
	{
		// a declared prop reads the instance (also before the flush), another prop and an element
		// without instance read the last stored value, whatever stored it
		name: 'get-last-stored',
		spec: ['ce.prop.get'],
		config: [{ name: 'plain' }, { name: 'back', reflect: true, type: 'Number' }, { name: 'extra', type: 'Number' }, { name: 'late' }],
		declared: [{ name: 'plain', fallback: 's:f' }, { name: 'back' }],
		steps: [
			prop('plain', 's:p'),
			attr('extra', '7'),
			prop('late', 'u'),
			connect,
			settle,
			attr('extra', '8'),
			prop('late', 's:l'),
			assign('plain', 's:q'),
			assign('back', 's:x'),
			settle,
			disconnect,
			settle,
			attr('plain', 'r'),
			prop('extra', 's:e'),
			removeAttr('back'),
			prop('late', 'n')
		]
	},
	{
		// the attribute of a prop without stored value is stored when the instance is created
		name: 'get-initial-attribute',
		spec: ['ce.prop.get', 'ce.lifecycle.reconnect'],
		config: [{ name: 'n', attribute: 'data-n', type: 'Number' }],
		declared: [{ name: 'n', fallback: 'i:3' }],
		steps: [attr('n', '5'), connect, settle, disconnect, settle, attr('n', '6'), connect, settle]
	},
	{
		name: 'set-before',
		spec: ['ce.prop.set-before'],
		config: [{ name: 'a', type: 'Number' }, { name: 'b', type: 'Boolean' }, { name: 'c' }],
		declared: [{ name: 'a', fallback: 'i:3' }, { name: 'b' }, { name: 'd', bindable: true }, { name: 'e', fallback: 's:f' }],
		steps: [
			prop('a', 's:1'),
			attr('a', '2'),
			prop('b', 's:'),
			prop('c', 's:rest'),
			prop('e', 's:1'),
			connect,
			// between the connection and the microtask that creates the instance
			prop('a', 'a:1,2'),
			prop('d', 'i:4'),
			prop('e', 'u'),
			settle
		]
	},
	{
		name: 'set-before-legacy',
		spec: ['ce.prop.set-before'],
		legacy: true,
		config: [{ name: 'a', type: 'Number' }, { name: 'c' }],
		declared: [{ name: 'a', fallback: 'i:3' }, { name: 'b', fallback: 'i:5' }],
		steps: [connect, prop('a', 's:1'), prop('b', 'u'), prop('c', 'n'), settle]
	},
	{
		name: 'set-undeclared',
		spec: ['ce.prop.set-undeclared'],
		config: [{ name: 'x', reflect: true }, { name: 'y', type: 'Boolean' }, { name: 'z' }],
		declared: [{ name: 'n', fallback: 'i:0' }],
		steps: [
			prop('x', 'i:1'),
			connect,
			settle,
			prop('x', 'i:2'),
			prop('y', 'i:0'),
			settle,
			prop('x', 's:3'),
			flush,
			prop('x', 's:3'),
			prop('z', 'u'),
			prop('y', 'n'),
			// setting a declared prop flushes, and so shows the pending changes too
			prop('n', 'i:1'),
			prop('x', 'a:1'),
			settle
		]
	},
	{
		name: 'attribute-change',
		spec: ['ce.attr.change'],
		config: [
			{ name: 's', type: 'String' },
			{ name: 'n', type: 'Number' },
			{ name: 'b', type: 'Boolean' },
			{ name: 'l', type: 'Array' },
			{ name: 'o', type: 'Object' },
			{ name: 'u' },
			{ name: 'r' }
		],
		declared: [
			{ name: 's', fallback: 's:f' },
			{ name: 'n', fallback: 'i:3' },
			{ name: 'b', fallback: 's:f' },
			{ name: 'l', fallback: 'i:4' },
			{ name: 'o', fallback: 'i:5' },
			{ name: 'u', fallback: 's:g', bindable: true }
		],
		steps: [
			attr('s', 'a'),
			attr('u', 'a'),
			connect,
			settle,
			...[['s', 'b'], ['n', '1'], ['b', 'false'], ['l', '[1]'], ['o', '2'], ['u', 'b'], ['r', 'b']].map(([k, v]) => attr(k, v)),
			settle,
			...[['s', ''], ['n', ''], ['l', ''], ['u', ''], ['r', '']].map(([k, v]) => attr(k, v)),
			flush,
			...['s', 'n', 'b', 'l', 'o', 'u', 'r'].map(removeAttr),
			settle
		]
	},
	{
		// two changes before a flush: the last one counts
		name: 'attribute-change-twice',
		spec: ['ce.attr.change', 'ce.reflect.update', 'ce.reflect.same-value'],
		config: [{ name: 'n', type: 'Number', reflect: true }, { name: 'm', type: 'Number', reflect: true }],
		declared: [{ name: 'n' }, { name: 'm' }],
		steps: [attr('n', '1'), connect, settle, attr('n', '02'), attr('n', '03'), settle, removeAttr('n'), attr('n', '003'), settle]
	},
	{
		name: 'reconnect-values',
		spec: ['ce.lifecycle.reconnect'],
		config: [
			{ name: 'kept', reflect: true, type: 'Number' },
			{ name: 'lost', type: 'Number' },
			{ name: 'other' }
		],
		declared: [{ name: 'kept' }, { name: 'lost' }, { name: 'fallen', fallback: 's:f' }],
		steps: [
			prop('kept', 'i:1'),
			attr('lost', '1'),
			connect,
			settle,
			assign('kept', 'i:2'),
			assign('lost', 'i:2'),
			assign('fallen', 's:g'),
			prop('other', 's:o'),
			settle,
			disconnect,
			settle,
			attr('id', 'new'),
			connect,
			settle,
			prop('lost', 'i:3'),
			attr('kept', '4'),
			disconnect,
			settle,
			connect,
			settle,
			// a move keeps the instance and its state
			assign('lost', 'i:5'),
			move,
			settle
		]
	},
	{
		name: 'reconnect-values-legacy',
		spec: ['ce.lifecycle.reconnect'],
		legacy: true,
		config: [
			{ name: 'kept', reflect: true, type: 'Number' },
			{ name: 'lost', type: 'Number' }
		],
		declared: [{ name: 'kept' }, { name: 'lost' }, { name: 'fallen', fallback: 's:f' }],
		steps: [
			attr('kept', '1'),
			attr('lost', '1'),
			connect,
			settle,
			assign('kept', 'i:2'),
			assign('lost', 'i:2'),
			assign('fallen', 's:g'),
			settle,
			disconnect,
			settle,
			connect,
			settle
		]
	},
	{
		// an assignment that no flush has reflected is not stored
		name: 'reconnect-before-flush',
		spec: ['ce.lifecycle.reconnect'],
		config: [{ name: 'kept', reflect: true, type: 'Number' }],
		declared: [{ name: 'kept', fallback: 'i:1' }],
		steps: [connect, settle, disconnect, assign('kept', 'i:2'), settle, connect, settle]
	},
	{
		name: 'reflect-initial',
		spec: ['ce.reflect.initial', 'ce.reflect.attribute-name'],
		config: [
			{ name: 'num', type: 'Number', reflect: true },
			{ name: 'flag', reflect: true },
			{ name: 'off', reflect: true },
			{ name: 'list', type: 'Array', reflect: true, attribute: 'data-list' },
			{ name: 'camelCase', reflect: true },
			{ name: 'none', reflect: true },
			{ name: 'set', reflect: true, type: 'Object' },
			{ name: 'unlisted', reflect: true }
		],
		declared: [
			{ name: 'num', fallback: 'i:3' },
			{ name: 'flag', fallback: 'true' },
			{ name: 'off', fallback: 'false' },
			{ name: 'list', fallback: 'a:1,2' },
			{ name: 'camelCase', fallback: 's:c' },
			{ name: 'none' },
			{ name: 'set', fallback: 'n' },
			{ name: 'silent', fallback: 's:x' }
		],
		steps: [prop('set', 's:v'), attr('off', 'x'), attr('num', '010'), prop('unlisted', 'i:1'), connect, settle]
	},
	{
		// the attributes written by the creation, before any flush
		name: 'reflect-initial-no-flush',
		spec: ['ce.reflect.initial'],
		config: [
			{ name: 'num', type: 'Number', reflect: true },
			{ name: 'text', reflect: true, attribute: 'data-text' }
		],
		declared: [{ name: 'num', fallback: 'i:3' }, { name: 'text', fallback: 's:t' }],
		steps: [connect, create(), settle]
	},
	{
		name: 'reflect-update',
		spec: ['ce.reflect.update'],
		config: [
			{ name: 'on', type: 'Boolean', reflect: true },
			{ name: 'num', type: 'Number', reflect: true },
			{ name: 'other', reflect: true, attribute: 'data-other' }
		],
		declared: [{ name: 'on' }, { name: 'num' }, { name: 'other', bindable: true }],
		steps: [
			attr('num', '8'),
			attr('data-other', 'o'),
			connect,
			settle,
			attr('on', 'false'),
			settle,
			removeAttr('on'),
			settle,
			attr('on', 'false'),
			flush,
			attr('num', '007'),
			settle,
			assign('num', 'i:9'),
			assign('other', 's:p'),
			settle,
			assign('num', 'n'),
			assign('other', 'u'),
			flush,
			prop('num', 'i:5'),
			prop('other', 's:q')
		]
	},
	{
		name: 'reflect-update-legacy',
		spec: ['ce.reflect.update'],
		legacy: true,
		config: [
			{ name: 'on', type: 'Boolean', reflect: true },
			{ name: 'num', type: 'Number', reflect: true }
		],
		declared: [{ name: 'on', fallback: 'false' }, { name: 'num' }],
		steps: [
			attr('num', '8'),
			connect,
			settle,
			attr('on', 'false'),
			attr('num', '007'),
			settle,
			assign('num', 'i:9'),
			assign('on', 'false'),
			flush,
			attr('num', '9'),
			prop('num', 'i:5')
		]
	},
	{
		name: 'same-value',
		spec: ['ce.reflect.same-value'],
		config: [
			{ name: 'on', type: 'Boolean', reflect: true },
			{ name: 'seven', type: 'Number', reflect: true },
			{ name: 'nan', type: 'Number', reflect: true },
			{ name: 'local', type: 'Number', reflect: true }
		],
		declared: [{ name: 'on' }, { name: 'seven' }, { name: 'nan' }, { name: 'local' }],
		steps: [
			attr('on', ''),
			attr('nan', 'x'),
			attr('local', '1'),
			connect,
			settle,
			prop('seven', 'i:7'),
			attr('on', 'false'),
			attr('seven', '007'),
			attr('nan', 'abc'),
			settle,
			// the props record holds 7 for `local`, the prop the value that the component assigned
			assign('local', 'i:8'),
			settle,
			attr('local', '01'),
			flush,
			attr('local', '08'),
			flush,
			assign('local', 'NaN'),
			flush,
			attr('local', 'abc'),
			settle
		]
	},
	{
		// a bound prop is read from the props record: when that is undefined and the prop has its
		// fallback, an attribute that converts to the fallback changes the record
		name: 'same-value-bound-fallback',
		spec: ['ce.reflect.same-value', 'ce.reflect.update'],
		config: [{ name: 'n', type: 'Number', reflect: true }],
		declared: [{ name: 'n', fallback: 'i:7', bindable: true }],
		steps: [attr('n', '5'), connect, settle, assign('n', 'u'), flush, attr('n', '007'), flush, attr('n', '0007'), flush]
	},
	{
		// the same with a local prop: re-evaluation gives an equal value
		name: 'same-value-local-fallback',
		spec: ['ce.reflect.same-value'],
		config: [{ name: 'n', type: 'Number', reflect: true }],
		declared: [{ name: 'n', fallback: 'i:7' }],
		steps: [connect, settle, attr('n', '007'), flush, attr('n', '0007'), flush]
	},
	{
		// a run of the reflect effect writes every reflected prop: an attribute that did not change its
		// prop is rewritten when another reflected prop changes, in the same flush or in a later one
		name: 'same-value-other-change',
		spec: ['ce.reflect.same-value', 'ce.reflect.update'],
		config: [
			{ name: 'on', type: 'Boolean', reflect: true },
			{ name: 'n', type: 'Number', reflect: true }
		],
		declared: [{ name: 'on' }, { name: 'n' }],
		steps: [
			attr('n', '7'),
			attr('on', ''),
			connect,
			settle,
			attr('n', '007'),
			attr('on', 'false'),
			settle,
			assign('on', 'false'),
			flush,
			attr('n', '07'),
			assign('on', 'true'),
			flush
		]
	},
	{
		// a change of something that is not reflected is pending: the flush leaves the attribute; then
		// two changes of the attribute, the last one back to the value that the prop has
		name: 'same-value-pending',
		spec: ['ce.reflect.same-value'],
		config: [{ name: 'n', type: 'Number', reflect: true }, { name: 'free', type: 'Number' }, { name: 'extra' }],
		declared: [{ name: 'n' }, { name: 'free' }],
		steps: [
			attr('n', '7'),
			connect,
			settle,
			assign('free', 'i:1'),
			attr('n', '007'),
			flush,
			attr('extra', 'x'),
			attr('n', '0007'),
			settle,
			attr('n', '8'),
			attr('n', '07'),
			flush,
			attr('free', '2'),
			attr('n', '00007'),
			settle
		]
	},
	{
		// a property set before the class is defined is stored when the instance is created, unconverted
		name: 'upgrade-own-properties',
		spec: ['ce.prop.get', 'ce.prop.set-before', 'ce.reflect.initial', 'ce.lifecycle.reconnect'],
		upgrade: true,
		config: [
			{ name: 'extra' },
			{ name: 'num', type: 'Number', reflect: true },
			{ name: 'on', type: 'Boolean', reflect: true, attribute: 'data-on' },
			{ name: 'side', type: 'Number' },
			{ name: 'unset' }
		],
		declared: [{ name: 'num', fallback: 'i:3' }, { name: 'on' }, { name: 'plain', fallback: 's:f' }],
		steps: [
			own('extra', 's:e'),
			own('num', 's:05'),
			own('on', 'i:0'),
			own('plain', 'n'),
			attr('side', '07'),
			define,
			connect,
			create(),
			settle,
			prop('extra', 's:g'),
			assign('plain', 's:lost'),
			assign('num', 'i:6'),
			settle,
			disconnect,
			settle,
			prop('side', 'i:1'),
			connect,
			settle
		]
	},
	{
		// the slot snippet is stored under `children` in place of a falsy value, and stays stored
		name: 'slot-children-undeclared',
		spec: ['ce.prop.get', 'ce.prop.set-before', 'ce.lifecycle.reconnect'],
		slot: true,
		config: [{ name: 'children' }, { name: 'other' }],
		declared: [{ name: 'n', fallback: 'i:0' }],
		steps: [
			prop('children', 'i:0'),
			prop('other', 'i:0'),
			connect,
			create(true),
			settle,
			disconnect,
			settle,
			empty,
			connect,
			create(false),
			settle,
			prop('children', 's:mine'),
			settle,
			disconnect,
			settle,
			connect,
			create(false),
			settle
		]
	},
	{
		// a truthy value stays; a declared prop
		name: 'slot-children-declared',
		spec: ['ce.prop.get', 'ce.prop.set-before', 'ce.lifecycle.reconnect'],
		slot: true,
		config: [],
		declared: [{ name: 'children', fallback: 's:f' }],
		steps: [
			prop('children', 's:mine'),
			connect,
			create(true),
			settle,
			disconnect,
			settle,
			prop('children', 's:'),
			connect,
			create(true),
			settle
		]
	},
	{
		name: 'same-value-legacy',
		spec: ['ce.reflect.same-value'],
		legacy: true,
		config: [
			{ name: 'n', type: 'Number', reflect: true },
			{ name: 'late', type: 'Number', reflect: true }
		],
		declared: [{ name: 'n' }, { name: 'late', fallback: 'i:7' }],
		steps: [
			attr('n', '7'),
			connect,
			settle,
			attr('n', '007'),
			attr('late', '007'),
			settle,
			assign('n', 'NaN'),
			assign('late', 'NaN'),
			flush,
			attr('n', 'abc'),
			attr('late', 'abc'),
			settle
		]
	},
	{
		name: 'reflect-boolean',
		spec: ['ce.reflect.boolean', 'ce.reflect.remove'],
		config: [{ name: 'on', type: 'Boolean', reflect: true, attribute: 'data-on' }],
		declared: [{ name: 'on' }],
		steps: [connect, settle, ...assignAll('on', ['true', 'false', 'i:0', 'u', 's:', 'n', 'NaN', 'false', 'a:', 'u', 's:false'])]
	},
	{
		name: 'reflect-json',
		spec: ['ce.reflect.json', 'ce.reflect.remove'],
		config: [
			{ name: 'list', type: 'Array', reflect: true },
			{ name: 'data', type: 'Object', reflect: true, attribute: 'data-o' }
		],
		declared: [{ name: 'list' }, { name: 'data', bindable: true }],
		steps: [
			attr('list', ' [1, 2] '),
			prop('data', 'a:3'),
			connect,
			settle,
			attr('list', '[ "q" , null,true]'),
			settle,
			...['a:', 's:q', 'i:7', 'true', 'NaN', 'n', 'a:4,5', 'u'].flatMap((c) => [assign('list', c), assign('data', c), flush])
		]
	},
	{
		name: 'reflect-plain',
		spec: ['ce.reflect.plain', 'ce.reflect.remove'],
		config: [
			{ name: 'num', type: 'Number', reflect: true },
			{ name: 'text', type: 'String', reflect: true },
			{ name: 'bare', reflect: true }
		],
		declared: [{ name: 'num' }, { name: 'text' }, { name: 'bare' }],
		steps: [
			connect,
			settle,
			...['s:q', 'i:-7', 'true', 'false', 'NaN', 's:', 'n', 'a:1,2', 'i:0', 'u'].flatMap((c) => [
				assign('num', c),
				assign('text', c),
				assign('bare', c),
				flush
			])
		]
	}
];

/* ------------------------------------------------------------------ random scenarios */

const NAMES = ['a', 'n', 'flag', 'fooBar', 'list', 'extra'];
const TYPES = [undefined, 'String', 'Number', 'Number', 'Boolean', 'Array', 'Object'];
const FALLBACKS = [undefined, undefined, 's:x', 'i:7', 'true', 'false'];
const VALUES = ['n', 'true', 'false', 'i:0', 'i:7', 's:', 's:q', 'NaN', 'a:1,2', 'u'];
const ATTRS = ['7', '007', '', 'x', 'abc', 'true', 'false'];
const JSONS = ['7', 'true', 'null', '"q"', '', '[1,2]', '[]'];

/** The bindings with a Boolean literal as initial value (PropsDefinition step 2.c). */
const boolsOf = (declared) => declared.filter((d) => d.fallback === 'true' || d.fallback === 'false').map((d) => d.name);

function genScenario(rng) {
	const legacy = rng.chance(0.3);
	const pool = rng.shuffle(NAMES);
	const config = pool.slice(0, rng.int(2, 3)).map((name) => ({
		name,
		attribute: rng.chance(0.3) ? 'data-' + name.toLowerCase() : undefined,
		reflect: rng.chance(0.75),
		type: rng.pick(TYPES)
	}));
	const declared = config
		.filter(() => rng.chance(0.85))
		.map((c) => ({ name: c.name, fallback: rng.pick(FALLBACKS), bindable: !legacy && rng.chance(0.4) }));
	declared.push({ name: pool[config.length], fallback: rng.pick(FALLBACKS) });
	const bools = boolsOf(declared);
	const defs = [
		...config.map((c) => ({ ...c, type: c.type ?? (bools.includes(c.name) ? 'Boolean' : undefined) })),
		...declared.filter((d) => !config.some((c) => c.name === d.name)).map((d) => ({ name: d.name }))
	];
	const attrNames = [...new Set(defs.map((d) => (d.attribute ?? d.name).toLowerCase()))];
	const isJson = (a) => ['Array', 'Object'].includes(defs.find((d) => (d.attribute ?? d.name).toLowerCase() === a)?.type);
	const setAttr = () => {
		const name = rng.pick(attrNames);
		return attr(name, rng.pick(isJson(name) ? JSONS : ATTRS));
	};
	const steps = [];
	for (let i = rng.int(1, 3); i > 0; i--) steps.push(rng.chance(0.5) ? setAttr() : prop(rng.pick(defs).name, rng.pick(VALUES)));
	steps.push(connect);
	if (rng.chance(0.3)) steps.push(prop(rng.pick(defs).name, rng.pick(VALUES)));
	steps.push(settle);
	let connected = true;
	for (let i = rng.int(9, 13); i > 0; i--) {
		const r = rng.next();
		if (r < 0.3) steps.push(setAttr());
		else if (r < 0.36) steps.push(removeAttr(rng.pick(attrNames)));
		else if (r < 0.48) steps.push(prop(rng.pick(defs).name, rng.pick(VALUES)));
		else if (r < 0.7 && connected) steps.push(assign(rng.pick(declared).name, rng.pick(VALUES)));
		else if (r < 0.87) steps.push(rng.pick([flush, settle]));
		else {
			steps.push(connected ? disconnect : connect, settle);
			connected = !connected;
		}
	}
	steps.push(settle);
	return { legacy, config, declared, steps };
}

/* ------------------------------------------------------------------ model and files */

function runModel(sc) {
	const names = [...new Set([...sc.config, ...sc.declared].map((p) => p.name))];
	const input = {
		legacy: !!sc.legacy,
		config: sc.config,
		declared: sc.declared,
		boolBindings: boolsOf(sc.declared),
		steps: sc.steps.filter((s) => s !== define && s !== empty),
		observe: names
	};
	const out = JSON.parse(execSync(model, { input: JSON.stringify(input), encoding: 'utf8', shell: '/bin/sh', cwd: root }));
	if (out.error) throw new Error(sc.name + ': ' + out.error);
	// nothing is compared before the creation of the first instance of an element that is upgraded;
	// a step that the model does not have leaves the state before it
	let i = 0;
	let hidden = !!sc.upgrade;
	const results = [];
	for (const s of sc.steps) {
		if (s.op === 'create') hidden = false;
		const r = s === define || s === empty ? results.at(-1) : out.steps[i++];
		if (r?.error) return { ...out, steps: [r] };
		results.push(hidden ? { ...r, hidden } : r);
	}
	return { ...out, steps: results };
}

/** The requirements that the steps of a random scenario exercise, read from the results of the model. */
function requirements(sc, out) {
	const reqs = new Set(['ce.prop.get']);
	const byAttr = (a) => out.definition.find((d) => (d.attribute !== null ? d.attribute === a : d.name.toLowerCase() === a));
	const declared = (d) => sc.declared.some((p) => p.name === d.name);
	const reflected = out.definition.filter((d) => d.reflect && declared(d));
	const KIND = { Boolean: 'boolean', Array: 'json', Object: 'json' };
	let before = null;
	let created = 0;
	sc.steps.forEach((s, i) => {
		const now = out.steps[i];
		const inst = before?.content;
		if (s.op === 'setProp' && !inst) reqs.add('ce.prop.set-before');
		if (s.op === 'setProp' && inst && !declared({ name: s.name })) reqs.add('ce.prop.set-undeclared');
		if ((s.op === 'setAttr' || s.op === 'removeAttr') && inst && byAttr(s.name)) reqs.add('ce.attr.change');
		if (now.content && !inst) {
			if (created++) reqs.add('ce.lifecycle.reconnect');
			if (reflected.length) reqs.add('ce.reflect.initial');
		}
		if ((s.op === 'flush' || s.op === 'settle') && inst && now.content) {
			if (reflected.length && before.attrs.join() !== now.attrs.join()) {
				reqs.add('ce.reflect.update');
				for (const d of reflected) if (now.attrs.some(([k]) => k === (d.attribute ?? d.name).toLowerCase())) reqs.add('ce.reflect.' + (KIND[d.type] ?? 'plain'));
			} else if (sc.steps[i - 1].op === 'setAttr' && reflected.includes(byAttr(sc.steps[i - 1].name))) reqs.add('ce.reflect.same-value');
		}
		before = now;
	});
	return [...reqs].sort();
}

function files(id, sc, out) {
	const tag = 'ce-f-p1904-' + id;
	const props = sc.config
		.map((c) => {
			const parts = [];
			if (c.attribute) parts.push(`attribute: ${JSON.stringify(c.attribute)}`);
			if (c.reflect) parts.push('reflect: true');
			if (c.type) parts.push(`type: ${JSON.stringify(c.type)}`);
			return `${c.name}: { ${parts.join(', ')} }`.replace('{  }', '{}');
		})
		.join(', ');
	const restKeys = new Set(out.definition.map((d) => d.name));
	for (const s of sc.steps) if (s.op === 'setAttr') restKeys.add(s.name.toLowerCase());
	for (const r of out.steps) for (const [k] of r.content?.rest ?? []) restKeys.add(k);
	for (const d of sc.declared) restKeys.delete(d.name);
	const init = (d) => (d.fallback === undefined ? '' : jsOf(d.fallback));
	const decl = sc.legacy
		? sc.declared.map((d) => `\texport let ${d.name}${init(d) && ' = ' + init(d)};`).join('\n')
		: `\tlet { ${[
				...sc.declared.map((d) => (d.bindable ? `${d.name} = $bindable(${init(d)})` : d.name + (init(d) && ' = ' + init(d)))),
				'...rest'
			].join(', ')} } = $props();`;
	const rest = sc.legacy ? '$$restProps' : 'rest';
	// the text of a function is not specified; the model has the String `<slot>` for the slot snippet
	const show = sc.slot ? `typeof v === 'function' ? 'function' : typeof v + ':' + String(v)` : `typeof v + ':' + String(v)`;
	const child = `<svelte:options customElement={{ ${sc.upgrade ? '' : `tag: '${tag}', `}props: { ${props} } }} />

<script module>
	let created = 0;
	const show = (v) => ${show};
	const keys = ${JSON.stringify([...restKeys].sort())};
</script>

<script>
${decl}
	const id = ++created;
	export function assign(name, value) {
${sc.declared.map((d) => `\t\tif (name === '${d.name}') ${d.name} = value;`).join('\n')}
	}
</script>

<i>{id}</i><p>{${sc.declared.map((d) => `'${d.name}=' + show(${d.name})`).join(" + '|' + ")}}</p><q>{keys.filter((k) => k in ${rest}).map((k) => k + '=' + show(${rest}[k])).join('|')}</q>${sc.slot ? '<slot />' : ''}
`;
	const join = (ps) => ps.map(([k, v]) => k + '=' + (v === 'string:<slot>' ? 'function' : v)).join('|');
	const expected = out.steps.map((r) => ({
		attrs: join(r.attrs),
		content: r.content && [String(r.content.gen + 1), join(r.content.values), join(r.content.rest)],
		props: join(r.props)
	}));
	const table = sc.steps
		.map((s, i) => {
			const step = [s.op, s.name, s.value].filter((x) => x !== undefined);
			const e = expected[i];
			if (out.steps[i].hidden) return `\t[${JSON.stringify(step)}]`;
			return `\t[${JSON.stringify(step)}, ${JSON.stringify(e.attrs)}, ${JSON.stringify(e.props)}, ${JSON.stringify(e.content)}]`;
		})
		.join(',\n');
	const names = [...new Set([...sc.config, ...sc.declared].map((p) => p.name))];
	const test = `// Generated by tools/lean-packages/${KEY}.js from the Lean model of custom elements
// (formal/lean/SvelteElements/Pkg19CustomElements04.lean, Annex D.12). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The steps of the program, each with the state after it as the model computes it: the attributes
 *  of the element (sorted), the properties of the element, and the content of the hosted instance
 *  (null without one: its number, its declared props and the other props it receives). */
const steps = [
${table}
];

const show = (v) => ${show};
const value = (c) =>
	c === 'u' ? undefined
	: c === 'n' ? null
	: c === 'true' ? true
	: c === 'false' ? false
	: c === 'NaN' ? NaN
	: c.startsWith('i:') ? Number(c.slice(2))
	: c.startsWith('a:') ? c.slice(2).split(',').filter(Boolean).map(Number)
	: c.slice(2);

export default defineTest({
	spec: ${JSON.stringify(sc.spec ?? requirements(sc, out))},
	description: ${JSON.stringify(`A custom element host follows the model of properties, attribute changes, reflection and reconnection (generated from the Lean model, scenario ${id}; client only: custom element classes exist only on the client)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, ${sc.upgrade ? 'instance, ' : ''}flushSync }) {
		const el = document.createElement('${tag}');
		const other = document.createElement('div');
		document.body.append(other);${sc.slot ? `\n\t\tel.append('text');` : ''}
		for (const [i, [[op, name, v], attrs, props, content]] of steps.entries()) {
			if (op === 'setAttr') el.setAttribute(name, v);
			else if (op === 'removeAttr') el.removeAttribute(name);
			else if (op === 'setProp'${sc.upgrade ? " || op === 'own'" : ''}) el[name] = value(v);${sc.upgrade ? `\n\t\t\telse if (op === 'define') customElements.define('${tag}', instance.element);` : ''}${sc.slot ? `\n\t\t\telse if (op === 'empty') el.replaceChildren();` : ''}
			else if (op === 'assign') el.assign?.(name, value(v));
			else if (op === 'connect') document.body.append(el);
			else if (op === 'disconnect') el.remove();
			else if (op === 'move') (el.parentNode === other ? document.body : other).append(el);
			else if (op === 'create') await Promise.resolve();
			else if (op === 'settle') await new Promise((r) => setTimeout(r, 0));
			else if (op === 'flush') flushSync();
${sc.upgrade ? `\t\t\tif (attrs === undefined) continue; // before the creation of the first instance\n` : ''}			const at = 'step ' + i + ' (' + [op, name, v].join(' ') + ')';
			const actual = [...el.attributes].map((a) => [a.name, a.value]).sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
			assert.equal(actual.map(([k, v]) => k + '=' + v).join('|'), attrs, 'attributes after ' + at);
			const shadow = el.shadowRoot;
			if (content === null) assert.equal(shadow.innerHTML, '', 'no instance after ' + at);
			else assert.deepEqual(['i', 'p', 'q'].map((n) => shadow.querySelector(n)?.textContent), content, 'instance, declared props and other props after ' + at);
			assert.equal(${JSON.stringify(names)}.map((k) => k + '=' + show(el[k])).join('|'), props, 'properties after ' + at);
		}
		el.remove();
		other.remove();
	}
});
`;
	return { 'Child.svelte': child, 'main.svelte': sc.upgrade ? `<script>\n\timport Child from './Child.svelte';\n\n\texport const element = Child.element;\n</script>\n` : `<script>\n\timport './Child.svelte';\n</script>\n`, 'test.js': test };
}

/** @type {Map<string, string>} */
const wanted = new Map();
const add = (id, sc, out) => {
	for (const [f, text] of Object.entries(files(id, sc, out))) wanted.set(path.join(id, f), text);
};
for (const sc of DIRECTED) {
	const out = runModel(sc);
	const bad = out.steps.find((s) => s.error);
	if (bad) throw new Error(sc.name + ': ' + bad.error);
	add(sc.name, sc, out);
}
for (let i = 0, seed = 1; i < RANDOM_TESTS; seed++) {
	const sc = genScenario(rngOf(seed * 7907));
	const out = runModel(sc);
	// a creation that throws (props_invalid_value) or an attribute that JSON.parse rejects ends the run
	if (out.steps.some((s) => s.error)) continue;
	add('host-' + String(i).padStart(3, '0'), sc, out);
	i++;
}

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
	console.log(`${path.relative(root, outDir)}: up to date (${wanted.size / 3} tests)`);
} else {
	fs.rmSync(outDir, { recursive: true, force: true });
	for (const [f, text] of wanted) {
		fs.mkdirSync(path.dirname(path.join(outDir, f)), { recursive: true });
		fs.writeFileSync(path.join(outDir, f), text);
	}
	console.log(`${path.relative(root, outDir)}: ${wanted.size / 3} tests`);
}
