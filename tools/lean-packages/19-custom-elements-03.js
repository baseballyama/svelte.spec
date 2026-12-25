#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-pkg-19-custom-elements-03 from the Lean
// model of formal/lean/SvelteElements/Pkg19CustomElements03*.lean: the props definition, attribute
// names, value conversions and props record of custom element hosts (Annex D.12).
//
//   node tools/lean-packages/19-custom-elements-03.js [--check] [--model "<command>"]
//
// Every test is a custom element component and a program: attribute changes, property writes,
// assignments by the component, connections, microtasks and flushes. The model gives the
// `observedAttributes` of the class and, after every step, the attributes of the element, what its
// instance shows and its property values. The scenarios in `DIRECTED` each aim at some requirements;
// the others are random. `--model` is a shell command that reads the JSON input on stdin (default:
// formal/lean/.lake/build/bin/svelte-model elements-pkg-19-custom-elements-03).

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const KEY = '19-custom-elements-03';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const outDir = path.join(root, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
const modelArg = args.indexOf('--model');
const model =
	modelArg >= 0
		? args[modelArg + 1]
		: path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' elements-pkg-' + KEY;
const RANDOM_TESTS = 24;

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

/* ------------------------------------------------------------------ directed scenarios */

/** @type {Array<{ name: string, spec: string[], legacy?: boolean, config: any[], declared: any[], steps: any[] }>} */
const DIRECTED = [
	{
		name: 'observed-order',
		spec: ['ce.class.observed-attributes', 'ce.attr.name-default', 'ce.attr.name-configured'],
		config: [{ name: 'zeta' }, { name: 'Ünit', attribute: 'data-ä' }, { name: 'camelProp' }, { name: 'ÉTÉ' }],
		declared: [{ name: 'beta' }, { name: 'Äb' }, { name: 'zeta' }, { name: 'ΣΑΣ' }, { name: 'aZ' }],
		steps: [
			attr('äb', '1'),
			attr('camelProp', '2'),
			attr('data-ä', '3'),
			attr('été', '4'),
			attr('σας', '5'),
			attr('AZ', '6'),
			attr('ünit', '7'),
			connect,
			settle,
			attr('äb', '8'),
			attr('ünit', '9'),
			attr('CamelProp', '10'),
			settle,
			removeAttr('σας'),
			removeAttr('ünit'),
			flush
		]
	},
	{
		// props passed under another name than the local one: the attribute and the property have the
		// name of the prop, and the fallback of an unlisted one gives no type either
		name: 'renamed-props',
		spec: ['ce.class.observed-attributes', 'ce.attr.name-default', 'ce.compile.no-inference-unlisted', 'ce.prop.record'],
		config: [{ name: 'n', type: 'Number' }],
		declared: [
			{ name: 'n', local: 'count', bindable: true },
			{ name: 'is-on', local: 'on', fallback: 'false' },
			{ name: 'Flag', local: 'other', fallback: 'true' }
		],
		steps: [
			attr('n', '7'),
			attr('count', 'c'),
			attr('is-on', ''),
			connect,
			settle,
			attr('flag', 'x'),
			attr('on', 'ignored'),
			assign('n', 'i:8'),
			settle,
			attr('n', '008'),
			attr('is-on', 'false'),
			settle,
			prop('is-on', 's:'),
			removeAttr('flag'),
			flush
		]
	},
	{
		// several props claim an attribute: PropNameForAttribute gives the first record
		name: 'shared-attribute',
		spec: ['ce.class.observed-attributes', 'ce.attr.name-default', 'ce.attr.name-configured', 'ce.lifecycle.attributes'],
		config: [
			{ name: 'first', attribute: 'k', type: 'Number' },
			{ name: 'second', attribute: 'k' },
			{ name: 'low' }
		],
		declared: [{ name: 'second', fallback: 's:f' }, { name: 'first' }, { name: 'low' }, { name: 'LOW', fallback: 's:g' }],
		steps: [attr('k', '5'), attr('low', 'a'), connect, settle, attr('k', '6'), attr('low', 'b'), settle, removeAttr('k'), removeAttr('low'), flush]
	},
	{
		name: 'unlisted-no-type',
		spec: ['ce.compile.no-inference-unlisted', 'ce.attr.type-string', 'ce.attr.type-boolean'],
		config: [{ name: 'listed' }],
		declared: [
			{ name: 'unlisted', fallback: 'false' },
			{ name: 'listed', fallback: 'false' },
			{ name: 'on', fallback: 'true' }
		],
		steps: [
			attr('unlisted', ''),
			attr('listed', ''),
			connect,
			settle,
			attr('unlisted', 'false'),
			attr('listed', 'false'),
			attr('on', 'x'),
			settle,
			removeAttr('unlisted'),
			removeAttr('listed'),
			flush,
			prop('unlisted', 's:'),
			prop('listed', 's:')
		]
	},
	{
		name: 'unlisted-no-type-legacy',
		spec: ['ce.compile.no-inference-unlisted', 'ce.attr.type-string', 'ce.attr.type-boolean'],
		legacy: true,
		config: [{ name: 'listed' }],
		declared: [
			{ name: 'unlisted', fallback: 'true' },
			{ name: 'listed', fallback: 'true' }
		],
		steps: [connect, settle, attr('unlisted', 'q'), attr('listed', 'q'), settle, removeAttr('unlisted'), removeAttr('listed'), flush]
	},
	{
		name: 'name-configured',
		spec: ['ce.attr.name-configured', 'ce.attr.unobserved', 'ce.class.observed-attributes', 'ce.attr.change-before'],
		config: [
			{ name: 'label', attribute: 'data-label' },
			{ name: 'count', attribute: 'n', type: 'Number' }
		],
		declared: [{ name: 'label' }, { name: 'count', fallback: 'i:3' }],
		steps: [
			attr('data-label', 'a'),
			connect,
			settle,
			attr('label', 'ignored'),
			settle,
			attr('n', '5'),
			attr('count', '6'),
			flush,
			removeAttr('label'),
			removeAttr('data-label'),
			settle
		]
	},
	{
		name: 'type-number',
		spec: ['ce.attr.type-number', 'ce.attr.change-before'],
		config: [
			{ name: 'a', type: 'Number' },
			{ name: 'b', type: 'Number' }
		],
		declared: [{ name: 'a', fallback: 'i:9' }],
		steps: [
			attr('a', '007'),
			attr('b', ' 5 '),
			connect,
			settle,
			attr('a', ''),
			attr('b', 'x'),
			settle,
			attr('a', '-3'),
			flush,
			removeAttr('a'),
			removeAttr('b'),
			settle
		]
	},
	{
		name: 'type-json',
		spec: ['ce.attr.type-json', 'ce.attr.change-before'],
		config: [
			{ name: 'list', type: 'Array' },
			{ name: 'obj', type: 'Object' }
		],
		declared: [{ name: 'list', fallback: 'i:1' }, { name: 'obj' }],
		steps: [
			attr('list', '[1,2]'),
			attr('obj', ''),
			connect,
			settle,
			attr('list', ''),
			attr('obj', '[]'),
			settle,
			attr('list', '["q",null,true]'),
			attr('obj', 'null'),
			flush,
			attr('obj', '"s"'),
			removeAttr('list'),
			flush,
			removeAttr('obj'),
			settle
		]
	},
	{
		name: 'type-boolean-absent',
		spec: ['ce.attr.type-boolean', 'ce.lifecycle.attributes'],
		config: [
			{ name: 'on', type: 'Boolean' },
			{ name: 'off', type: 'Boolean' },
			{ name: 'bare', type: 'Boolean' }
		],
		declared: [{ name: 'on', fallback: 'true' }, { name: 'off', fallback: 's:f' }, { name: 'bare' }],
		steps: [
			connect,
			settle,
			attr('on', 'false'),
			attr('off', ''),
			attr('bare', 'x'),
			settle,
			removeAttr('on'),
			removeAttr('off'),
			removeAttr('bare'),
			flush,
			disconnect,
			settle,
			connect,
			settle
		]
	},
	{
		name: 'unknown-attributes',
		spec: ['ce.lifecycle.unknown-attributes', 'ce.lifecycle.attributes', 'ce.attr.unobserved'],
		config: [{ name: 'n', type: 'Number' }],
		declared: [{ name: 'n' }],
		steps: [
			attr('id', 'i'),
			attr('data-x', '1'),
			attr('ö', 'z'),
			attr('n', '4'),
			connect,
			settle,
			attr('data-x', '2'),
			removeAttr('id'),
			attr('data-y', '3'),
			settle,
			flush,
			disconnect,
			settle,
			connect,
			settle
		]
	},
	{
		name: 'unknown-attributes-legacy',
		spec: ['ce.lifecycle.unknown-attributes', 'ce.lifecycle.attributes', 'ce.attr.unobserved'],
		legacy: true,
		config: [{ name: 'n', type: 'Number' }],
		declared: [{ name: 'n', fallback: 'i:1' }],
		steps: [attr('id', 'i'), attr('data-x', '1'), connect, settle, attr('data-x', '2'), removeAttr('id'), attr('n', '2'), settle]
	},
	{
		name: 'attributes-stored-first',
		spec: ['ce.lifecycle.attributes', 'ce.attr.change-before', 'ce.prop.set-no-conversion'],
		config: [{ name: 'foo', attribute: 'data-foo', type: 'Number' }, { name: 'bar', type: 'Number' }, { name: 'baz', attribute: 'z', type: 'Boolean' }],
		declared: [{ name: 'foo' }, { name: 'bar' }, { name: 'baz' }],
		// the attributes `foo` and `baz` are not observed, but name a prop: they give its value when none is stored
		steps: [attr('foo', '1'), attr('baz', 'x'), attr('bar', '3'), prop('bar', 's:4'), attr('data-foo', '2'), connect, settle]
	},
	{
		name: 'set-boolean',
		spec: ['ce.prop.set-boolean'],
		config: [
			{ name: 'a', type: 'Boolean', reflect: true },
			{ name: 'b', type: 'Boolean' }
		],
		declared: [{ name: 'a', fallback: 'true' }],
		steps: [
			prop('a', 's:'),
			prop('b', 'n'),
			connect,
			settle,
			prop('a', 'n'),
			prop('a', 'i:0'),
			prop('a', 'u'),
			prop('a', 'NaN'),
			prop('b', 'i:0'),
			settle,
			prop('b', 'u'),
			flush,
			prop('b', 'a:1'),
			settle,
			disconnect,
			settle
		]
	},
	{
		name: 'set-boolean-bound',
		spec: ['ce.prop.set-boolean', 'ce.prop.record'],
		config: [{ name: 'a', type: 'Boolean', reflect: true }],
		declared: [{ name: 'a', bindable: true }],
		steps: [attr('a', ''), connect, settle, prop('a', 'n'), prop('a', 's:x'), prop('a', 'i:0'), assign('a', 'false'), flush, prop('a', 'a:')]
	},
	{
		name: 'set-no-conversion',
		spec: ['ce.prop.set-no-conversion'],
		config: [
			{ name: 'a', type: 'Number' },
			{ name: 'b', type: 'Array' },
			{ name: 'c' }
		],
		declared: [{ name: 'a' }, { name: 'c', fallback: 's:f' }],
		steps: [
			prop('a', 's:007'),
			prop('b', 's:[1]'),
			prop('c', 'true'),
			connect,
			settle,
			prop('a', 's:5'),
			prop('b', 's:[2]'),
			settle,
			prop('c', 'n'),
			prop('c', 'u'),
			prop('a', 'true'),
			prop('b', 'false'),
			flush,
			prop('a', 'a:1,2'),
			prop('b', 'a:3'),
			flush
		]
	},
	{
		// WritePropReference: an array set on an unbound prop with $bindable() is stored as a state
		// proxy, a bound prop and a prop that is not bindable get the array itself
		name: 'set-array-bindable',
		spec: ['ce.prop.set-no-conversion', 'ce.prop.record', 'bindable.assign.proxy'],
		config: [{ name: 'b' }],
		declared: [{ name: 'b', bindable: true }, { name: 'late', bindable: true }, { name: 'plain' }],
		steps: [
			prop('b', 'a:1'),
			connect,
			settle,
			prop('b', 'a:2'),
			prop('late', 'a:3'),
			prop('plain', 'a:4'),
			attr('late', 'x'),
			settle,
			prop('late', 'a:5'),
			disconnect,
			settle,
			connect,
			settle,
			prop('late', 'a:6')
		]
	},
	{
		name: 'record-bindable',
		spec: ['ce.prop.record', 'ce.attr.change-same'],
		config: [
			{ name: 'n', type: 'Number', reflect: true },
			{ name: 'm', type: 'Number', reflect: true }
		],
		declared: [{ name: 'n', bindable: true }, { name: 'm' }],
		steps: [
			attr('n', '7'),
			attr('m', '7'),
			connect,
			settle,
			assign('n', 'i:8'),
			assign('m', 'i:8'),
			flush,
			attr('n', '008'),
			attr('m', '007'),
			flush,
			prop('n', 'i:9'),
			prop('m', 'i:9'),
			attr('n', '008'),
			attr('m', '007'),
			settle,
			assign('n', 'NaN'),
			assign('m', 'NaN'),
			flush,
			attr('n', 'abc'),
			attr('m', 'abc'),
			flush
		]
	},
	{
		// the record has no property for n when the instance is created: later assignments stay local,
		// also after an attribute has given the record a property
		name: 'record-bindable-late',
		spec: ['ce.prop.record', 'ce.attr.change-same'],
		config: [{ name: 'n', type: 'Number', reflect: true }],
		declared: [{ name: 'n', bindable: true }],
		steps: [connect, settle, attr('n', '7'), flush, assign('n', 'i:8'), flush, attr('n', '007'), flush, prop('n', 'i:9'), attr('n', '7'), settle]
	},
	{
		name: 'record-legacy',
		spec: ['ce.prop.record', 'ce.attr.change-same'],
		legacy: true,
		config: [
			{ name: 'n', type: 'Number', reflect: true },
			{ name: 'late', type: 'Number' }
		],
		declared: [{ name: 'n' }, { name: 'late', fallback: 'i:1' }],
		steps: [
			attr('n', '7'),
			connect,
			settle,
			assign('n', 'i:8'),
			flush,
			attr('n', '008'),
			flush,
			attr('n', '007'),
			flush,
			attr('late', '7'),
			settle,
			assign('late', 'i:8'),
			settle,
			attr('late', '007'),
			settle,
			prop('n', 'u'),
			prop('late', 'u')
		]
	},
	{
		name: 'reconnect-record',
		spec: ['ce.prop.record', 'ce.lifecycle.attributes'],
		config: [{ name: 'n', type: 'Number' }],
		declared: [{ name: 'n', bindable: true, fallback: 'i:3' }],
		// the second instance is created with a record that has n, so its prop is bound
		steps: [
			connect,
			settle,
			attr('n', '7'),
			settle,
			assign('n', 'i:8'),
			settle,
			disconnect,
			settle,
			connect,
			settle,
			assign('n', 'i:8'),
			settle,
			attr('n', '7'),
			settle
		]
	}
];

/* ------------------------------------------------------------------ random scenarios */

/** The local name of a declared prop. */
const localOf = (d) => d.local ?? d.name;

const NAMES = ['a', 'n', 'flag', 'fooBar', 'Äb', 'ÇaVa', 'list', 'extra'];
const TYPES = [undefined, 'String', 'Number', 'Boolean', 'Array', 'Object'];
const FALLBACKS = [undefined, undefined, 's:x', 'i:3', 'true', 'false'];
const VALUES = ['n', 'true', 'false', 'i:0', 'i:7', 's:', 's:q', 's:007', 'NaN', 'a:1,2', 'u'];
const ATTRS = ['7', '007', '', 'x', ' 5 ', '-3', 'true', 'false', 'null', '"q"'];
const JSONS = ['5', 'true', 'null', '"q"', '', '[1,2]', '[]', '[true,null,"q"]'];

/** The bindings with a Boolean literal as initial value, by their local names (PropsDefinition step 2.c). */
const boolsOf = (declared) => declared.filter((d) => d.fallback === 'true' || d.fallback === 'false').map(localOf);

function genScenario(rng) {
	const legacy = rng.chance(0.3);
	const pool = rng.shuffle(NAMES);
	const config = pool.slice(0, rng.int(1, 3)).map((name) => ({
		name,
		attribute: rng.chance(0.3) ? 'data-' + name.toLowerCase() : undefined,
		reflect: rng.chance(0.4),
		type: rng.pick(TYPES)
	}));
	const declare = (name) => ({ name, fallback: rng.pick(FALLBACKS), bindable: !legacy && rng.chance(0.5) });
	const declared = config.filter(() => rng.chance(0.8)).map((c) => declare(c.name));
	declared.push(declare(pool[config.length]));
	const bools = boolsOf(declared);
	const defs = [
		...config.map((c) => ({ ...c, type: c.type ?? (bools.includes(c.name) ? 'Boolean' : undefined) })),
		...declared.filter((d) => !config.some((c) => c.name === d.name)).map((d) => ({ name: d.name }))
	];
	const attrNames = [...new Set([...defs.map((d) => (d.attribute ?? d.name).toLowerCase()), ...defs.map((d) => d.name.toLowerCase()), 'data-x'])];
	const isJson = (a) => {
		const d = defs.find((d) => (d.attribute ? d.attribute === a : d.name.toLowerCase() === a)) ?? defs.find((d) => d.name === a);
		return d?.type === 'Array' || d?.type === 'Object';
	};
	const setAttr = () => {
		const name = rng.pick(attrNames);
		return attr(name, rng.pick(isJson(name) ? JSONS : ATTRS));
	};
	const steps = [];
	for (let i = rng.int(1, 3); i > 0; i--) steps.push(rng.chance(0.7) ? setAttr() : prop(rng.pick(defs).name, rng.pick(VALUES)));
	steps.push(connect, settle);
	let connected = true;
	for (let i = rng.int(7, 10); i > 0; i--) {
		const r = rng.next();
		if (r < 0.32) steps.push(setAttr());
		else if (r < 0.4) steps.push(removeAttr(rng.pick(attrNames)));
		else if (r < 0.58) steps.push(prop(rng.pick(defs).name, rng.pick(VALUES)));
		else if (r < 0.76 && connected) steps.push(assign(rng.pick(declared).name, rng.pick(VALUES)));
		else if (r < 0.86) steps.push(flush);
		else if (r < 0.9 && connected) steps.push(move);
		else if (r < 0.94) {
			steps.push(connected ? disconnect : connect, settle);
			connected = !connected;
		} else steps.push(settle);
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
		// String.prototype.toLowerCase is an oracle of the model: its values on the names of the component
		lower: [...new Set([...names, ...sc.config.flatMap((c) => c.attribute ?? [])])].map((n) => [n, n.toLowerCase()]),
		steps: sc.steps,
		observe: names
	};
	const out = JSON.parse(execSync(model, { input: JSON.stringify(input), encoding: 'utf8', shell: '/bin/sh', cwd: root }));
	if (out.error) throw new Error(sc.name + ': ' + out.error);
	return out;
}

/** The requirements that the steps of a random scenario exercise, read from the results of the model. */
function requirements(sc, out) {
	const reqs = new Set(['ce.class.observed-attributes']);
	const lower = (s) => s.toLowerCase();
	const byAttr = (a) => out.definition.find((d) => (d.attribute !== null ? d.attribute === a : lower(d.name) === a));
	const TYPE_REQ = { Number: 'number', Boolean: 'boolean', Array: 'json', Object: 'json', String: 'string' };
	let before = null;
	sc.steps.forEach((s, i) => {
		const now = out.steps[i];
		const inst = before?.content;
		if (s.op === 'setAttr' || s.op === 'removeAttr') {
			const d = byAttr(s.name);
			if (d && (s.op === 'setAttr' || before?.attrs.some(([k]) => k === s.name))) {
				reqs.add('ce.attr.type-' + (TYPE_REQ[d.type] ?? 'string'));
				reqs.add(d.attribute !== null ? 'ce.attr.name-configured' : 'ce.attr.name-default');
				if (!inst && s.op === 'setAttr') reqs.add('ce.attr.change-before');
				if (!sc.config.some((c) => c.name === d.name) && sc.declared.some((p) => p.name === d.name && boolsOf([p]).length)) reqs.add('ce.compile.no-inference-unlisted');
			}
			if (!d && inst) reqs.add('ce.attr.unobserved');
		}
		if (s.op === 'setProp') {
			const d = out.definition.find((d) => d.name === s.name);
			if (d.type !== 'Boolean') reqs.add('ce.prop.set-no-conversion');
			else if (s.value !== 'true' && s.value !== 'false') reqs.add('ce.prop.set-boolean');
		}
		if ((s.op === 'assign' || s.op === 'setProp') && inst && sc.declared.some((d) => d.name === s.name)) reqs.add('ce.prop.record');
		if (now.content && !inst && now.attrs.length > 0) {
			reqs.add('ce.lifecycle.attributes');
			if (now.attrs.some(([k]) => !byAttr(k) && !out.definition.some((d) => d.name === k))) reqs.add('ce.lifecycle.unknown-attributes');
		}
		before = now;
	});
	return [...reqs].sort();
}

function files(id, sc, out) {
	const tag = 'ce-f-p1903-' + id;
	const key = (n) => (/^[\p{ID_Start}$_][\p{ID_Continue}$]*$/u.test(n) ? n : JSON.stringify(n));
	const props = sc.config
		.map((c) => {
			const parts = [];
			if (c.attribute) parts.push(`attribute: ${JSON.stringify(c.attribute)}`);
			if (c.reflect) parts.push('reflect: true');
			if (c.type) parts.push(`type: ${JSON.stringify(c.type)}`);
			return `${key(c.name)}: { ${parts.join(', ')} }`.replace('{  }', '{}');
		})
		.join(', ');
	const restKeys = new Set(out.definition.map((d) => d.name));
	for (const s of sc.steps) if (s.op === 'setAttr') restKeys.add(s.name.replace(/[A-Z]/g, (c) => c.toLowerCase()));
	for (const r of out.steps) for (const [k] of r.content?.rest ?? []) restKeys.add(k);
	for (const d of sc.declared) restKeys.delete(d.name);
	const init = (d) => (d.fallback === undefined ? '' : jsOf(d.fallback));
	const decl = sc.legacy
		? sc.declared.map((d) => `\texport let ${d.name}${init(d) && ' = ' + init(d)};`).join('\n')
		: `\tlet { ${[
				...sc.declared.map((d) => (d.local ? `${key(d.name)}: ` : '') + (d.bindable ? `${localOf(d)} = $bindable(${init(d)})` : localOf(d) + (init(d) && ' = ' + init(d)))),
				'...rest'
			].join(', ')} } = $props();`;
	const rest = sc.legacy ? '$$restProps' : 'rest';
	const child = `<svelte:options customElement={{ tag: '${tag}', props: { ${props} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ${JSON.stringify([...restKeys].sort())};
</script>

<script>
${decl}
	const id = ++created;
	export function assign(name, value) {
${sc.declared.map((d) => `\t\tif (name === '${d.name}') ${localOf(d)} = value;`).join('\n')}
	}
</script>

<i>{id}</i><p>{${sc.declared.map((d) => `'${d.name}=' + show(${localOf(d)})`).join(" + '|' + ")}}</p><q>{keys.filter((k) => k in ${rest}).map((k) => k + '=' + show(${rest}[k])).join('|')}</q>
`;
	const join = (ps) => ps.map(([k, v]) => k + '=' + v).join('|');
	const expected = out.steps.map((r) => ({
		attrs: join(r.attrs),
		content: r.content && [String(r.content.gen + 1), join(r.content.values), join(r.content.rest)],
		props: r.props
	}));
	// For a step that sets a property to an array: whether the property is then a state proxy
	// (sec-writepropreference step 3) or, for a prop whose type is not "Boolean", the array itself.
	const booleans = out.definition.filter((d) => d.type === 'Boolean').map((d) => d.name);
	const arrays = {};
	sc.steps.forEach((s, i) => {
		if (s.op === 'setProp' && s.value.startsWith('a:') && !booleans.includes(s.name)) arrays[i] = out.steps[i].proxied.includes(s.name) ? 'proxy' : 'same';
	});
	const identity = Object.keys(arrays).length > 0;
	const test = `// Generated by tools/lean-packages/${KEY}.js from the Lean model of custom elements
// (formal/lean/SvelteElements/Pkg19CustomElements03.lean, Annex D.12). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The steps of the program. */
const steps = ${JSON.stringify(sc.steps)};

/** The attributes that the class observes, as the model computes them. */
const observedAttributes = ${JSON.stringify(out.observedAttributes)};
${identity ? `
/** For the steps that set a property to an array: whether the property then is that array ('same')
 *  or a state proxy, which an unbound prop with $bindable() stores ('proxy'). */
const arrays = ${JSON.stringify(arrays)};
` : ''}
/** After each step, as the model computes it: the attributes of the element (sorted), the content
 *  of the hosted instance (null without one: its number, its declared props and the other props it
 *  receives) and the values of the properties of the element. */
const expected = ${JSON.stringify(expected)};

const show = (v) => typeof v + ':' + String(v);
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
	description: ${JSON.stringify(`A custom element host follows the model of attribute names, conversions and the props record (generated from the Lean model, scenario ${id}; client only: custom element classes exist only on the client)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		assert.deepEqual([...customElements.get('${tag}').observedAttributes], observedAttributes);
		const el = document.createElement('${tag}');
		const other = document.createElement('div');
		document.body.append(other);
		for (let i = 0; i < steps.length; i++) {
			const s = steps[i];
			if (s.op === 'setAttr') el.setAttribute(s.name, s.value);
			else if (s.op === 'removeAttr') el.removeAttribute(s.name);
			else if (s.op === 'setProp') ${identity ? `{
				const v = value(s.value);
				el[s.name] = v;
				if (arrays[i]) assert.equal(el[s.name] === v ? 'same' : 'proxy', arrays[i], 'the array after step ' + i);
			}` : 'el[s.name] = value(s.value);'}
			else if (s.op === 'assign') el.assign?.(s.name, value(s.value));
			else if (s.op === 'connect') document.body.append(el);
			else if (s.op === 'disconnect') el.remove();
			else if (s.op === 'move') (el.parentNode === other ? document.body : other).append(el);
			else if (s.op === 'settle') await new Promise((r) => setTimeout(r, 0));
			else if (s.op === 'flush') flushSync();
			const e = expected[i];
			const at = 'step ' + i + ' (' + JSON.stringify(s) + ')';
			const attrs = [...el.attributes].map((a) => [a.name, a.value]).sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
			assert.equal(attrs.map(([k, v]) => k + '=' + v).join('|'), e.attrs, 'attributes after ' + at);
			const shadow = el.shadowRoot;
			if (e.content === null) assert.equal(shadow.innerHTML, '', 'no instance after ' + at);
			else {
				const content = ['i', 'p', 'q'].map((n) => shadow.querySelector(n)?.textContent);
				assert.deepEqual(content, e.content, 'instance, declared props and other props after ' + at);
			}
			for (const [k, v] of e.props) assert.equal(show(el[k]), v, 'property ' + k + ' after ' + at);
		}
		el.remove();
		other.remove();
	}
});
`;
	return { 'Child.svelte': child, 'main.svelte': `<script>\n\timport './Child.svelte';\n</script>\n`, 'test.js': test };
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
	const sc = genScenario(rngOf(seed * 7919));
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
