#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-pkg-19-custom-elements-01 from the Lean
// model of formal/lean/SvelteElements/Pkg19CustomElements01*.lean: the evaluation of client modules
// of custom element components, `extend` and the shadow root (Annex D.12).
//
//   node tools/lean-packages/19-custom-elements-01.js [--check] [--model "<command>"]
//
// Every test is a program of modules (components and plain JavaScript modules), loaded one after
// the other, and a few elements of the tags that they define with operations on them. The model
// gives, for each module, what it throws, what it outputs, its `element` and the registry after it;
// and for each element the calls of `attachShadow`, its members and where its nodes are after every
// operation. The scenarios in `DIRECTED` each aim at some requirements; the others are random.
// `--model` is a shell command that reads the JSON input on stdin (default:
// formal/lean/.lake/build/bin/svelte-model elements-pkg-19-custom-elements-01).

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const KEY = '19-custom-elements-01';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const outDir = path.join(root, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
const modelArg = args.indexOf('--model');
const model =
	modelArg >= 0
		? args[modelArg + 1]
		: path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' elements-pkg-' + KEY;
const RANDOM_TESTS = 30;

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

/* ------------------------------------------------------------------ JavaScript forms (parseEx of the model) */

const lit = (code) => ['lit', code];
const str = (s) => ['lit', 's:' + s];
const name = (n) => ['name', n];
const param = ['param'];
const typeOf = (n) => ['typeof', n];
const obj = (o) => ['obj', Object.entries(o)];
const log = (e) => ['log', e];
const set = (n, e) => ['set', n, e];
const throws = (e) => ['throw', e];
const arrow = (body, ret) => ['arrow', body, ret];
const returns = (e) => ['value', e];
const sub = (...bodies) => ['sub', bodies];
const cls = (fields = {}, proto = {}, statics = {}) => ({ fields: Object.entries(fields), proto: Object.entries(proto), statics: Object.entries(statics) });
const htmlClass = (body = cls()) => ['html', body];
const mode = (m, rest = {}) => obj({ mode: m, ...rest });

const importFrom = (id, ...names) => ['import', id, names.map((n) => (Array.isArray(n) ? n : [n, n]))];
const decl = (n, e) => ['decl', n, e];
const stmt = (e) => ['stmt', e];
const defineClass = (n) => ['defineClass', n];
const defineElement = (n, id) => ['defineElement', n, id];

const js = (id, ...script) => ({ id, js: true, script });
const comp = (id, attr, more = {}) => ({ id, attr, declared: [], script: [], inst: [], ...more });

const setAttr = (n, value) => ({ op: 'setAttr', name: n, value });
const setProp = (n, value) => ({ op: 'setProp', name: n, value });
const append = (n) => ({ op: 'append', n });
const remove = (n) => ({ op: 'remove', n });
const [connect, disconnect, settle, flush] = ['connect', 'disconnect', 'settle', 'flush'].map((op) => ({ op }));
/** The whole life of an instance, twice, with light DOM. */
const LIFE = [append(1), setAttr('p', 'a'), connect, append(2), settle, append(3), setProp('p', 's:b'), remove(1), disconnect, settle, setProp('p', 's:c'), connect, settle, append(4), setAttr('p', 'd'), flush, disconnect, connect, settle];

/* ------------------------------------------------------------------ directed scenarios */

// Tags are written without the prefix of the test, which `files` and `runModel` add ('t-a').
const DIRECTED = [
	{
		name: 'scope-module-script',
		spec: ['ce.compile.config-scope', 'ce.class.shadow-init', 'ce.class.extend'],
		globals: [['P1901_G', 's:global']],
		modules: [
			comp(
				'a',
				{
					tag: 't-a',
					shadow: mode(name('MODE'), { delegatesFocus: name('focus') }),
					extend: arrow([log(name('MODE')), log(typeOf('local')), log(typeOf('fn')), log(name('P1901_G')), log(name('X')), set('MODE', str('changed')), log(name('MODE'))], sub(cls({}, { hi: 10 })))
				},
				{
					script: [decl('MODE', str('open')), decl('focus', lit('false')), decl('X', str('module')), stmt(log(str('first'))), stmt(set('MODE', str('closed'))), stmt(log(str('last')))],
					// an instance binding named like a global or like a module binding does not hide it
					inst: [decl('local', lit('i:1')), decl('fn', lit('i:2')), decl('P1901_G', str('instance')), decl('X', str('instance'))],
					declared: ['p']
				}
			),
			comp('b', { tag: 't-b', extend: arrow([log(name('MODE'))], returns(param)) }, { inst: [importFrom('a', 'MODE')] })
		],
		elements: [{ tag: 't-a', members: ['hi', 'p'], steps: LIFE }]
	},
	{
		name: 'scope-instance-import',
		spec: ['ce.compile.config-scope', 'ce.class.shadow-init', 'ce.class.extend'],
		modules: [
			js('lib', decl('MODE', str('closed')), decl('mixin', arrow([log(str('mixin'))], sub(cls({ kind: 'i:1' }, { hello: 11 }, { formAssociated: 12 })))), decl('other', str('other'))),
			comp('a', { tag: 't-a', shadow: mode(name('M')), extend: name('mixin') }, { inst: [importFrom('lib', ['MODE', 'M'], 'mixin')], declared: ['p'] }),
			comp('b', { tag: 't-b', shadow: mode(name('MODE')), extend: name('m2') }, { script: [importFrom('lib', 'MODE')], inst: [importFrom('lib', ['mixin', 'm2'])], declared: ['p'] })
		],
		elements: [
			{ tag: 't-a', members: ['kind', 'hello', 'p'], statics: ['formAssociated'], steps: LIFE },
			{ tag: 't-b', members: ['kind', 'hello'], statics: ['formAssociated'], steps: [connect, settle] }
		]
	},
	{
		name: 'scope-instance-binding-unresolved',
		spec: ['ce.compile.config-scope', 'ce.compile.define'],
		modules: [
			comp('a', { tag: 't-a', shadow: mode(name('MODE')) }, { inst: [decl('MODE', str('open'))] }),
			comp('b', { tag: 't-a', extend: name('ext') }, { inst: [decl('ext', str('x'))] }),
			comp('c', { tag: 't-a', extend: arrow([log(typeOf('MODE')), log(typeOf('ext'))], returns(param)) }, { inst: [decl('MODE', str('open')), decl('ext', lit('n'))], declared: ['p'] })
		],
		elements: [{ tag: 't-a', members: ['p'], steps: [connect, settle] }]
	},
	{
		name: 'scope-order-of-evaluation',
		spec: ['ce.compile.config-scope', 'ce.class.extend', 'ce.class.shadow-init'],
		modules: [
			// the script ends before the configuration is evaluated, and shadow is evaluated before extend
			comp(
				'a',
				{ tag: 't-a', shadow: mode(name('m')), extend: arrow([log(name('n')), set('m', str('closed')), log(name('m'))], returns(param)) },
				{ script: [decl('m', str('open')), decl('n', lit('i:1')), stmt(set('n', lit('i:2'))), stmt(log(name('n'))), stmt(set('n', lit('i:3')))], declared: ['p'] }
			),
			// a script that throws defines nothing and evaluates nothing of the configuration
			comp('b', { tag: 't-b', shadow: mode(name('missing')), extend: arrow([log(str('never'))], returns(param)) }, { script: [stmt(log(str('b'))), stmt(throws(str('boom'))), stmt(log(str('not reached')))] }),
			comp('c', { tag: 't-b', extend: arrow([log(str('c')), throws(lit('i:7'))], returns(param)) }),
			comp('d', { tag: 't-b' })
		],
		elements: [{ tag: 't-a', members: ['p'], steps: [connect, settle] }]
	},
	{
		name: 'scope-shadow-before-extend',
		spec: ['ce.compile.config-scope', 'ce.class.shadow-init', 'ce.class.extend'],
		modules: [
			// the object literal assigns the variable that is the value of `extend`, and a property reads it again
			comp(
				'a',
				{ tag: 't-a', shadow: mode(name('m'), { x: set('ext', arrow([log(str('new')), log(name('m'))], sub(cls({}, { hi: 23 })))), y: typeOf('ext') }), extend: name('ext') },
				{ script: [decl('m', str('closed')), decl('ext', arrow([log(str('old'))], returns(param)))], declared: ['p'] }
			),
			// an exception of the literal: `extend` is not called, nothing is defined
			comp('b', { tag: 't-b', shadow: mode(name('missing')), extend: arrow([log(str('never'))], returns(param)) }),
			// `extend` is called once although its tag is already defined
			comp('c', { tag: 't-a', shadow: mode(str('open')), extend: arrow([log(str('c'))], sub(cls())) }),
			comp('d', { tag: 't-b' })
		],
		elements: [{ tag: 't-a', members: ['hi', 'p'], steps: LIFE }]
	},
	{
		name: 'element-with-and-without-tag',
		spec: ['ce.compile.element', 'ce.compile.define', 'ce.compile.no-define', 'ce.compile.no-element'],
		modules: [
			comp('a', { tag: 't-a' }),
			comp('b', { shadow: 'none' }, { declared: ['p'] }),
			comp('c', {}),
			comp('d', 'absent'),
			comp('e', 'null'),
			comp('f', ['tag', 't-f']),
			js('u', defineElement('t-u', 'b'), defineElement('t-v', 'c'))
		],
		elements: [{ tag: 't-u', members: ['p'], steps: LIFE }, { tag: 't-v', members: [], steps: [connect, settle] }]
	},
	{
		name: 'element-with-compile-option',
		spec: ['ce.compile.element', 'ce.compile.define', 'ce.compile.no-define', 'ce.class.extend'],
		option: true,
		modules: [
			comp('a', 'absent', { declared: ['p'] }),
			comp('b', 'null'),
			comp('c', { extend: arrow([], sub(cls({ x: 'i:1' }), cls({ x: 'i:2' }, { y: 13 }))) }, { declared: ['p'] }),
			comp('d', { tag: 't-d' }),
			js('u', defineElement('t-a', 'a'), defineElement('t-b', 'b')),
			comp('v', { tag: 't-v' }, { script: [defineElement('t-c', 'c')] })
		],
		elements: [{ tag: 't-a', members: ['p'], steps: LIFE }, { tag: 't-c', members: ['x', 'y', 'p'], steps: [connect, settle, disconnect, settle] }]
	},
	{
		name: 'element-of-extend',
		spec: ['ce.class.extend', 'ce.compile.element', 'ce.compile.define', 'ce.compile.define-twice'],
		modules: [
			comp('a', { tag: 't-a', extend: arrow([], sub(cls({ x: 's:a' }), cls({ x: 's:b' }, { m: 14 }), cls({}, { m: 15 }))) }, { declared: ['p'] }),
			comp('b', { tag: 't-b', extend: arrow([], returns(param)) }),
			comp('c', { extend: arrow([], returns(lit('i:5'))) }),
			comp('d', { tag: 't-d', extend: arrow([], returns(lit('i:5'))) }),
			comp('e', { tag: 't-e', extend: arrow([], htmlClass()) }),
			// a class that extend keeps, and a second component whose extend returns it although it is registered
			comp('f', { tag: 't-f', extend: arrow([set('saved', param)], returns(param)) }, { script: [decl('saved', lit('n'))] }),
			comp('g', { tag: 't-g', extend: arrow([], returns(name('saved'))) }, { inst: [importFrom('f', 'saved')] }),
			comp('h', { extend: arrow([], returns(name('saved'))) }, { inst: [importFrom('f', 'saved')] })
		],
		elements: [{ tag: 't-a', members: ['x', 'm', 'p'], steps: LIFE }]
	},
	{
		name: 'define-twice',
		spec: ['ce.compile.define-twice', 'ce.compile.define', 'ce.compile.element'],
		modules: [
			comp('a', { tag: 't-a' }, { declared: ['p'] }),
			comp('b', { tag: 't-a', extend: arrow([log(str('b'))], sub(cls())) }),
			comp('c', ['tag', 't-c']),
			comp('d', { tag: 't-a', shadow: 'none' }),
			comp('e', { tag: 't-c' }),
			// a tag that a plain module defines
			js('u', defineClass('t-u')),
			comp('f', { tag: 't-u' }),
			// a tag that the script of the component defines itself
			comp('g', { tag: 't-g' }, { script: [defineClass('t-g'), stmt(log(str('g')))] }),
			js('v', defineClass('t-a')),
			comp('h', { tag: 't-h' })
		],
		elements: [{ tag: 't-a', members: ['p'], steps: [connect, settle, setProp('p', 'i:1')] }]
	},
	{
		name: 'define-hmr',
		spec: ['ce.compile.define-hmr', 'ce.compile.define', 'ce.compile.element', 'ce.class.extend'],
		hmr: true,
		modules: [
			js('u', defineClass('t-u')),
			// nothing of the configuration is evaluated: neither the unresolved name nor extend
			comp('a', { tag: 't-u', shadow: mode(name('missing')), extend: arrow([log(str('never'))], returns(param)) }, { script: [stmt(log(str('a')))] }),
			comp('b', { tag: 't-b', extend: arrow([log(str('b'))], sub(cls({ x: 'i:1' }))) }, { declared: ['p'] }),
			comp('c', { tag: 't-b', extend: arrow([log(str('never'))], sub(cls())) }),
			comp('d', ['tag', 't-b']),
			comp('e', { extend: arrow([log(str('e'))], returns(param)) }),
			comp('f', { tag: 't-f' }),
			comp('g', { tag: 't-g' }, { script: [defineClass('t-g')] }),
			comp('h', 'absent')
		],
		elements: [{ tag: 't-b', members: ['x', 'p'], steps: LIFE }]
	},
	{
		name: 'register-by-user-code',
		spec: ['ce.compile.no-define', 'ce.compile.define-twice', 'ce.compile.element'],
		modules: [
			comp('a', { props: ['p'] }, { declared: ['p'] }),
			comp('b', { extend: arrow([], sub(cls({ x: 'i:1' }))) }),
			js('u', defineElement('t-one', 'a')),
			// a class can be registered once
			js('v', defineElement('t-two', 'a')),
			js('w', defineElement('t-one', 'b')),
			js('x', defineElement('t-two', 'b')),
			comp('c', { tag: 't-one' })
		],
		elements: [{ tag: 't-one', members: ['p'], steps: LIFE }, { tag: 't-two', members: ['x'], steps: [connect, settle] }]
	},
	{
		name: 'shadow-none',
		spec: ['ce.class.shadow-none', 'ce.class.extend', 'ce.lifecycle.target'],
		modules: [
			comp('a', { tag: 't-a', shadow: 'none' }, { declared: ['p'] }),
			// attachShadow of the returned class is not called either
			comp('b', { tag: 't-b', shadow: 'none', extend: arrow([], sub(cls({ x: 'i:1' }, { attachShadow: 1, m: 16 }))) }, { declared: ['p'] })
		],
		elements: [{ tag: 't-a', members: ['p'], steps: LIFE }, { tag: 't-b', members: ['x', 'm', 'p'], steps: LIFE }]
	},
	{
		name: 'shadow-open',
		spec: ['ce.class.shadow-default', 'ce.lifecycle.target', 'ce.class.extend'],
		modules: [
			comp('a', { tag: 't-a' }, { declared: ['p'] }),
			comp('b', { tag: 't-b', shadow: 'open', extend: arrow([], sub(cls({}, { attachShadow: 1 }))) }, { declared: ['p'] })
		],
		elements: [{ tag: 't-a', members: ['p'], steps: LIFE }, { tag: 't-b', members: ['p'], steps: LIFE }]
	},
	{
		name: 'shadow-init',
		spec: ['ce.class.shadow-init', 'ce.lifecycle.target'],
		modules: [
			comp('a', { tag: 't-a', shadow: mode(str('closed')) }, { declared: ['p'] }),
			comp('b', { tag: 't-b', shadow: mode(str('open'), { delegatesFocus: lit('true'), slotAssignment: str('manual'), clonable: lit('false') }) }, { declared: ['p'] }),
			comp('c', { tag: 't-c', shadow: obj({ serializable: lit('true'), mode: name('m') }) }, { script: [decl('m', str('closed'))], declared: ['p'] })
		],
		elements: ['t-a', 't-b', 't-c'].map((tag) => ({ tag, members: ['p'], steps: LIFE }))
	},
	{
		name: 'shadow-init-attach-shadow',
		spec: ['ce.class.shadow-init', 'ce.class.extend', 'ce.lifecycle.target'],
		modules: [1, 2, 3, 4, 5, 6].map((i) =>
			comp('m' + i, { tag: 't-m' + i, shadow: mode(str(i % 2 ? 'closed' : 'open'), { delegatesFocus: lit('true') }), extend: arrow([], sub(cls({ x: 'i:' + i }, { attachShadow: i }), cls())) }, { declared: ['p'] })
		),
		elements: [1, 2, 3, 4, 5, 6].map((i) => ({ tag: 't-m' + i, members: ['x', 'p'], steps: LIFE }))
	},
	{
		name: 'extend-members',
		spec: ['ce.class.extend', 'ce.prop.get'],
		modules: [
			comp(
				'a',
				{
					tag: 't-a',
					// a field with the name of a prop is the value of the element until the instance takes it as the prop
					extend: arrow([], sub(cls({ x: 'i:1', both: 's:base', p: 's:field' }, { m: 17, n: 18 }, { formAssociated: 19, s: 20 }), cls({ both: 's:derived' }, { n: 21 }, { s: 22 })))
				},
				{ declared: ['p', 'q'] }
			)
		],
		elements: [
			{ tag: 't-a', members: ['x', 'both', 'p', 'm', 'n', 'q'], statics: ['formAssociated', 's'], steps: [append(1), connect, settle, setProp('p', 's:set'), flush, setProp('x', 'i:9'), disconnect, settle, connect, settle, setProp('q', 'i:3')] },
			{ tag: 't-a', members: ['p', 'x'], steps: [setAttr('id', 'i'), connect, disconnect, settle, setProp('p', 's:own'), connect, settle, flush] }
		]
	}
];

/* ------------------------------------------------------------------ random scenarios */

const TAGS = ['t-a', 't-b', 't-c', 't-d'];

function genScenario(rng) {
	const hmr = rng.chance(0.35);
	const option = rng.chance(0.35);
	const modules = [js('lib', decl('open', str('open')), decl('closed', str('closed')), decl('mix', arrow([log(str('mix'))], sub(cls({ lib: 'i:1' }, { libm: 30 })))))];
	const count = rng.int(5, 9);
	let nextMember = 31;
	const body = () => {
		const fields = {};
		const proto = {};
		const statics = {};
		if (rng.chance(0.6)) fields[rng.pick(['x', 'y'])] = 'i:' + rng.int(0, 9);
		if (rng.chance(0.6)) proto[rng.pick(['m', 'n'])] = nextMember++;
		if (rng.chance(0.4)) proto.attachShadow = rng.int(1, 6);
		if (rng.chance(0.3)) statics.s = nextMember++;
		return cls(fields, proto, statics);
	};
	const untagged = [];
	for (let i = 0; i < count; i++) {
		const id = 'c' + i;
		if (rng.chance(0.18)) {
			const src = untagged.length && rng.chance(0.7) ? rng.pick(untagged) : null;
			modules.push(js(id, src ? defineElement(rng.pick(TAGS), src) : defineClass(rng.pick(TAGS))));
			continue;
		}
		if (rng.chance(0.12)) {
			modules.push(comp(id, rng.pick(['absent', 'null'])));
			if (option) untagged.push(id);
			continue;
		}
		const script = [decl('own', str(rng.pick(['open', 'closed']))), stmt(log(str(id)))];
		const inst = [importFrom('lib', 'closed', ['mix', 'mixin']), decl('local', lit('i:1'))];
		if (rng.chance(0.3)) script.push(stmt(set('own', str(rng.pick(['open', 'closed'])))));
		if (rng.chance(0.08)) script.push(stmt(throws(str('stop'))));
		const attr = {};
		if (rng.chance(0.8)) attr.tag = rng.pick(TAGS);
		else untagged.push(id);
		const s = rng.int(0, 5);
		if (s === 1) attr.shadow = 'open';
		if (s === 2) attr.shadow = 'none';
		if (s > 2) attr.shadow = mode(rng.pick([name('own'), name('closed'), str('open'), name('own'), rng.chance(0.3) ? name('local2') : str('closed')]), rng.chance(0.5) ? { delegatesFocus: lit(rng.pick(['true', 'false'])) } : {});
		const e = rng.int(0, 6);
		if (e === 1) attr.extend = name('mixin');
		if (e === 2) attr.extend = arrow([log(typeOf('local')), log(name('own')), set('own', str('late'))], returns(param));
		if (e === 3 || e === 4) attr.extend = arrow([log(name('closed'))], sub(...Array.from({ length: rng.int(1, 3) }, body)));
		if (e === 5) attr.extend = rng.pick([arrow([], htmlClass()), arrow([], returns(lit('i:0'))), arrow([throws(str('no'))], returns(param)), name('local')]);
		modules.push(comp(id, attr, { script, inst, declared: rng.chance(0.8) ? ['p'] : ['q', 'p'] }));
	}
	const steps = () => {
		const out = [];
		let connected = false;
		const light = [];
		for (let i = rng.int(8, 12); i > 0; i--) {
			const r = rng.int(0, 9);
			if (r < 2) {
				light.push(light.length + 1);
				out.push(append(light.length));
			} else if (r === 2 && light.length) out.push(remove(rng.pick(light)));
			else if (r === 3) out.push(setAttr('p', rng.pick(['a', 'b'])));
			else if (r === 4) out.push(setProp('p', rng.pick(['i:1', 's:q', 'n'])));
			else if (r === 5) out.push(flush);
			else if (r < 8) {
				out.push(connected ? disconnect : connect);
				connected = !connected;
				if (rng.chance(0.8)) out.push(settle);
			} else out.push(settle);
		}
		if (!connected) out.push(connect);
		out.push(settle);
		return out;
	};
	return { hmr, option, modules, elements: TAGS.map((tag) => ({ tag, members: ['p', 'x', 'y', 'm', 'n', 'lib', 'libm'], statics: ['s'], steps: steps() })) };
}

/* ------------------------------------------------------------------ model and files */

const attrOf = (sc, m, tag) => {
	if (typeof m.attr === 'string' || m.attr === undefined) return m.attr ?? 'absent';
	if (Array.isArray(m.attr)) return ['tag', tag(m.attr[1])];
	return { ...m.attr, tag: m.attr.tag && tag(m.attr.tag) };
};

const itemOf = (tag) => (it) => (it[0] === 'defineClass' || it[0] === 'defineElement' ? [it[0], tag(it[1]), ...it.slice(2)] : it);

const namesOf = (sc) =>
	[...new Set(sc.modules.flatMap((m) => [...[m.script].flat().filter((it) => it[0].startsWith('define')).map((it) => it[1]), ...(Array.isArray(m.attr) ? [m.attr[1]] : m.attr?.tag ? [m.attr.tag] : [])]))].sort();

function runModel(id, sc) {
	const tag = (t) => `ce-f-p1901-${id}-${t.slice(2)}`;
	const input = {
		globals: sc.globals ?? [],
		names: namesOf(sc).map(tag),
		modules: sc.modules.map((m) => ({ id: m.id, hmr: !!sc.hmr, option: !!sc.option && !m.js, attr: attrOf(sc, m, tag), declared: m.declared ?? [], script: m.script.map(itemOf(tag)), inst: m.inst ?? [] })),
		elements: sc.elements.map((e) => ({ ...e, tag: tag(e.tag) }))
	};
	const out = JSON.parse(execSync(model, { input: JSON.stringify(input), encoding: 'utf8', shell: '/bin/sh', cwd: root }));
	if (out.error) throw new Error(id + ': ' + out.error);
	return out;
}

/** A value code of the model (`Val.ofCode`) as JavaScript source. */
function jsOf(code) {
	if (code === 'u') return 'undefined';
	if (code === 'n') return 'null';
	if (code === 'true' || code === 'false' || code === 'NaN') return code;
	if (code.startsWith('i:')) return code.slice(2);
	if (code.startsWith('s:')) return `'${code.slice(2)}'`;
	throw new Error('bad code ' + code);
}

const ATTACH = {
	1: 'return super.attachShadow(init);',
	2: "return super.attachShadow({ ...init, mode: 'closed' });",
	3: "super.attachShadow(init); return (this.__other = document.createElement('div'));",
	4: 'return null;',
	5: 'super.attachShadow(init); return null;',
	6: "return (this.__other = document.createElement('div'));"
};

function classJs(b, base) {
	const parts = [
		...b.fields.map(([n, v]) => `${n} = ${jsOf(v)};`),
		...b.proto.map(([n, i]) => (n === 'attachShadow' ? `attachShadow(init) { (this.__calls ??= []).push([${i}, init]); ${ATTACH[i]} }` : `${n}() { return 'member ${i}'; }`)),
		...b.statics.map(([n, i]) => `static ${n} = 'member ${i}';`)
	];
	return `class extends ${base} {${parts.length ? ' ' + parts.join(' ') + ' ' : ''}}`;
}

/** An expression or statement of the model as JavaScript source. Every arrow function records its argument. */
function exJs(e) {
	switch (e[0]) {
		case 'lit': return jsOf(e[1]);
		case 'name': return e[1];
		case 'param': return 'C';
		case 'typeof': return 'typeof ' + e[1];
		case 'obj': return `{ ${e[1].map(([k, v]) => `${k}: ${exJs(v)}`).join(', ')} }`;
		case 'set': return `${e[1]} = ${exJs(e[2])}`;
		case 'log': return `console.log(${exJs(e[1])})`;
		case 'throw': return `throw ${exJs(e[1])}`;
		case 'arrow': {
			const [kind, r] = e[2];
			const lines = ['globalThis.__p1901_calls.push(C)', ...e[1].map(exJs)];
			if (kind === 'value') lines.push(`return ${exJs(r)}`);
			else if (kind === 'html') lines.push(`return ${classJs(r, 'HTMLElement')}`);
			else {
				r.forEach((b, i) => lines.push(`const K${i} = ${classJs(b, i ? `K${i - 1}` : 'C')}`));
				lines.push(`return K${r.length - 1}`);
			}
			return `(C) => { ${lines.join('; ')}; }`;
		}
	}
	throw new Error('bad expression ' + JSON.stringify(e));
}

function files(id, sc, out) {
	const tag = (t) => `ce-f-p1901-${id}-${t.slice(2)}`;
	const fileOf = (mid) => './' + mid + (sc.modules.find((m) => m.id === mid).js ? '.js' : '.svelte');
	const itemJs = (exported) => (it) => {
		switch (it[0]) {
			case 'import': return `import { ${it[2].map(([x, l]) => (x === l ? x : `${x} as ${l}`)).join(', ')} } from '${fileOf(it[1])}';`;
			case 'decl': return `${exported ? 'export ' : ''}let ${it[1]} = ${exJs(it[2])};`;
			case 'stmt': return exJs(it[1]) + ';';
			case 'defineClass': return `customElements.define('${tag(it[1])}', class extends HTMLElement {});`;
			case 'defineElement': return `import Component_${it[2]} from '${fileOf(it[2])}';\ncustomElements.define('${tag(it[1])}', Component_${it[2]}.element);`;
		}
	};
	const result = {};
	for (const m of sc.modules) {
		const script = m.script.map(itemJs(true)).join('\n');
		if (m.js) {
			result[m.id + '.js'] = script + '\n';
			continue;
		}
		const a = attrOf(sc, m, tag);
		let options = '';
		if (a === 'null') options = '<svelte:options customElement={null} />\n\n';
		else if (Array.isArray(a)) options = `<svelte:options customElement="${a[1]}" />\n\n`;
		else if (a !== 'absent') {
			const parts = [];
			if (a.tag) parts.push(`tag: '${a.tag}'`);
			if (a.props) parts.push(`props: { ${a.props.map((p) => p + ': {}').join(', ')} }`);
			if (a.shadow) parts.push(`shadow: ${typeof a.shadow === 'string' ? `'${a.shadow}'` : exJs(a.shadow)}`);
			if (a.extend) parts.push(`extend: ${exJs(a.extend)}`);
			options = `<svelte:options\n\tcustomElement={{\n${parts.map((p) => '\t\t' + p).join(',\n')}\n\t}}\n/>\n\n`;
		}
		const indent = (s) => s.replace(/^(?=.)/gm, '\t');
		const inst = [...m.inst.map(itemJs(false)), `let { ${m.declared.join(', ')} } = $props();`, `const show = (v) => typeof v + ':' + String(v);`].join('\n');
		result[m.id + '.svelte'] =
			options +
			(script ? `<script module>\n${indent(script)}\n</script>\n\n` : '') +
			`<script>\n${indent(inst)}\n</script>\n\n<p>{[${m.declared.map((p) => `'${p}=' + show(${p})`).join(', ')}].join('|')}</p>\n`;
	}
	result['main.svelte'] = `<script>\n\t// the modules are evaluated one after the other by the test\n\texport const load = [${sc.modules.map((m) => `() => import('${fileOf(m.id)}')`).join(', ')}];\n</script>\n`;

	const names = namesOf(sc).map(tag);
	const modules = out.modules.map((r, i) => ({
		id: sc.modules[i].id,
		threw: r.threw,
		out: r.out,
		// the numbers of the classes C with which `extend` was called
		calls: r.events.filter(Array.isArray).map(([, c]) => c),
		element: r.threw === null ? r.element : undefined,
		registry: r.registry
	}));
	const elements = out.elements.flatMap((e, i) => {
		if (!e) return [];
		const { owner, steps: states, ...rest } = e;
		const literal = Array.isArray(sc.modules.find((m) => m.id === owner).attr.shadow);
		return [{ tag: tag(sc.elements[i].tag), literal, ...rest, steps: sc.elements[i].steps, states }];
	});
	const show = (v) => JSON.stringify(v);
	const listJs = (xs) => `[\n${xs.map((x) => '\t' + show(x)).join(',\n')}\n]`;
	result['test.js'] = `// Generated by tools/lean-packages/${KEY}.js from the Lean model of the evaluation of modules
// (formal/lean/SvelteElements/Pkg19CustomElements01.lean, Annex D.12). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The names whose registration is observed. */
const names = ${show(names)};

/** For each module, as the model computes it: what its evaluation throws, what it outputs, the
 *  numbers of the classes with which \`extend\` was called, the \`element\` property of its component
 *  (null: undefined; a class with its number, the number of classes from it down to the class of a
 *  component and that component, and whether it is an HTMLElement class; or the type of another
 *  value), and the numbers of the classes registered for \`names\` afterwards. */
const modules = ${listJs(modules)};
${elements.length ? `
/** For each element: whether the configuration has an object literal as \`shadow\` (every element gets
 *  its one value), the call of attachShadow by the constructor and all calls, with those of
 *  super.attachShadow (null: the method of HTMLElement; otherwise the number of the method), the
 *  mode of the shadow root, the static members of the class, and the state after the construction and after each step: element.shadowRoot, the child
 *  nodes of the element, of its shadow root and of the node that a custom attachShadow returned, what
 *  the instance shows, and the members of the element. */
const elements = ${listJs(elements)};
` : ''}
const show = (v) => (typeof v === 'object' && v !== null) || typeof v === 'function' ? typeof v : typeof v + ':' + String(v);
const exception = (e) => (e instanceof Error || e instanceof DOMException ? e.name : 'thrown ' + show(e));
${elements.length ? `const value = (c) => c === 'n' ? null : c.startsWith('i:') ? Number(c.slice(2)) : c.slice(2);
const entries = (o) => Object.entries(o).map(([k, v]) => [k, show(v)]);
const nodes = (parent) => parent ? [...parent.children].map((n) => (n.localName === 'p' ? 'inst' : Number(n.dataset.n))) : [];
` : ''}
export default defineTest({
	spec: ${show(sc.spec ?? requirements(sc, out))},
	description: ${show(`The evaluation of the modules of custom element components follows the model: definitions, element, extend and the shadow root (generated from the Lean model, scenario ${id}; client only: custom element classes exist only on the client)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: ${!!sc.option}${sc.hmr ? ', hmr: true' : ''} },

	async test({ assert${elements.length ? ', flushSync' : ''}, instance, logs }) {
		const calls = (globalThis.__p1901_calls = []);
${(sc.globals ?? []).map(([n, v]) => `\t\tglobalThis.${n} = ${jsOf(v)};\n`).join('')}		/** The classes by their number in the model. */
		const classes = new Map();
		const same = (number, c, message) => {
			assert.equal(typeof c, 'function', message);
			if (classes.has(number)) assert.ok(classes.get(number) === c, message + ' is class ' + number);
			else {
				assert.ok(![...classes.values()].includes(c), message + ' is a new class');
				classes.set(number, c);
			}
		};
		for (let i = 0; i < modules.length; i++) {
			const m = modules[i];
			const at = ' (module ' + m.id + ')';
			const [out, called] = [logs.length, calls.length];
			let threw = null;
			let component;
			try {
				component = (await instance.load[i]()).default;
			} catch (e) {
				threw = exception(e);
			}
			assert.equal(threw, m.threw, 'exception' + at);
			assert.deepEqual(logs.slice(out).map(show), m.out, 'output' + at);
			assert.equal(calls.length - called, m.calls.length, 'calls of extend' + at);
			m.calls.forEach((c, k) => same(c, calls[called + k], 'the argument of extend' + at));
			if (threw === null) {
				const element = component?.element;
				if (m.element === null) assert.equal(element, undefined, 'element' + at);
				else if ('value' in m.element) assert.equal(typeof element, m.element.value, 'element' + at);
				else {
					same(m.element.class, element, 'element' + at);
					assert.equal(element.prototype instanceof HTMLElement, m.element.html, 'HTMLElement' + at);
					if (m.element.host !== null && m.calls.length) {
						let c = element;
						for (let k = 0; k < m.element.host[0]; k++) c = Object.getPrototypeOf(c);
						if (m.element.host[1] === m.id) assert.ok(c === calls[called], 'the class that extend extended' + at);
					}
				}
			}
			names.forEach((n, k) => {
				const c = customElements.get(n);
				if (m.registry[k] === null) assert.equal(c, undefined, n + ' is not defined' + at);
				else same(m.registry[k], c, n + at);
			});
		}
${elements.length ? `
		const attachShadow = HTMLElement.prototype.attachShadow;
		/** The shadow root of each element. */
		const roots = new Map();
		HTMLElement.prototype.attachShadow = function (init) {
			(this.__calls ??= []).push([null, init]);
			roots.set(this, attachShadow.call(this, init));
			return roots.get(this);
		};
		const shown = (calls) => calls.map(([who, init]) => [who, entries(init)]);
		try {
			for (const e of elements) {
				const el = document.createElement(e.tag);
				const root = roots.get(el) ?? null;
				const attachCalls = el.__calls ?? [];
				assert.deepEqual(shown(attachCalls.slice(0, 1)), e.ctorCalls, 'the call of attachShadow by the constructor of ' + e.tag);
				assert.deepEqual(shown(attachCalls), e.calls, 'calls of attachShadow for ' + e.tag);
				if (e.literal) assert.ok(document.createElement(e.tag).__calls[0][1] === attachCalls[0][1], 'the value of the object literal for ' + e.tag);
				assert.equal(root && root.mode, e.attached, 'the shadow root of ' + e.tag);
				for (const [n, member] of e.statics) assert.equal(el.constructor[n], member === null ? undefined : 'member ' + member, 'static ' + n);
				const observe = (state, at) => {
					assert.equal(el.shadowRoot && el.shadowRoot.mode, state.shadowRoot, 'shadowRoot' + at);
					assert.deepEqual(nodes(el), state.element, 'child nodes of the element' + at);
					assert.deepEqual(nodes(root), state.shadow, 'child nodes of the shadow root' + at);
					assert.deepEqual(nodes(el.__other), state.other, 'child nodes of the other node' + at);
					const p = [el, root, el.__other].map((n) => n && [...n.children].find((c) => c.localName === 'p')).find(Boolean);
					assert.equal(p ? p.textContent : null, state.shows && state.shows.join('|'), 'the instance' + at);
					for (const [n, v] of state.members) {
						const x = el[n];
						assert.equal(v.startsWith('member ') ? x.call(el) : show(x), v, 'member ' + n + at);
					}
				};
				observe(e.first, ' of a new ' + e.tag);
				for (let i = 0; i < e.steps.length; i++) {
					const s = e.steps[i];
					if (s.op === 'setAttr') el.setAttribute(s.name, s.value);
					else if (s.op === 'setProp') el[s.name] = value(s.value);
					else if (s.op === 'connect') document.body.append(el);
					else if (s.op === 'disconnect') el.remove();
					else if (s.op === 'settle') await new Promise((r) => setTimeout(r, 0));
					else if (s.op === 'flush') flushSync();
					else if (s.op === 'append') {
						const b = document.createElement('b');
						b.dataset.n = s.n;
						el.append(b);
					} else if (s.op === 'remove') el.querySelector(':scope > [data-n="' + s.n + '"]')?.remove();
					observe(e.states[i], ' of ' + e.tag + ' after step ' + i + ' ' + JSON.stringify(s));
				}
				assert.equal((el.__calls ?? []).length, e.calls.length, 'attachShadow is not called again for ' + e.tag);
				el.remove();
				await new Promise((r) => setTimeout(r, 0));
			}
		} finally {
			HTMLElement.prototype.attachShadow = attachShadow;
		}
` : ''}		delete globalThis.__p1901_calls;
${(sc.globals ?? []).map(([n]) => `\t\tdelete globalThis.${n};\n`).join('')}	}
});
`;
	return result;
}

/** The requirements that a random scenario exercises, read from the results of the model. */
function requirements(sc, out) {
	const reqs = new Set();
	const defined = new Set();
	sc.modules.forEach((m, i) => {
		const r = out.modules[i];
		const a = m.attr;
		const t = Array.isArray(a) ? a[1] : a?.tag;
		if (!m.js) {
			const ce = sc.option || typeof a === 'object';
			if (!ce) reqs.add('ce.compile.no-element');
			else {
				if (t && defined.has(t) && r.threw === 'NotSupportedError') reqs.add('ce.compile.define-twice');
				if (t && defined.has(t) && sc.hmr && r.threw === null) reqs.add('ce.compile.define-hmr');
				if (t && !defined.has(t) && r.threw === null) reqs.add('ce.compile.define');
				if (!t && r.threw === null) reqs.add('ce.compile.no-define');
				if (r.threw === null && r.element) reqs.add('ce.compile.element');
				if (r.events.includes('shadow') || r.events.includes('extend')) reqs.add('ce.compile.config-scope');
				if (r.threw === null && r.events.some(Array.isArray)) reqs.add('ce.class.extend');
			}
		}
		namesOf(sc).forEach((n, k) => r.registry[k] !== null && defined.add(n));
	});
	for (const e of out.elements) {
		if (!e) continue;
		if (e.ctorCalls.length === 0) reqs.add('ce.class.shadow-none');
		else if (Array.isArray(sc.modules.find((m) => m.id === e.owner).attr.shadow)) reqs.add('ce.class.shadow-init');
		else reqs.add('ce.class.shadow-default');
	}
	return [...reqs].sort();
}

/** @type {Map<string, string>} */
const wanted = new Map();
let tests = 0;
const add = (id, sc, out) => {
	tests++;
	for (const [f, text] of Object.entries(files(id, sc, out))) wanted.set(path.join(id, f), text);
};
for (const sc of DIRECTED) {
	const out = runModel(sc.name, sc);
	if (out.elements.some((e) => !e)) throw new Error(sc.name + ': an element cannot be constructed');
	add(sc.name, sc, out);
}
for (let i = 0, seed = 1; i < RANDOM_TESTS; seed++) {
	const id = 'mods-' + String(i).padStart(3, '0');
	const sc = genScenario(rngOf(seed * 7919));
	const out = runModel(id, sc);
	// a module that imports a module that threw is outside the model
	const threw = (mid) => out.modules[sc.modules.findIndex((m) => m.id === mid)].threw !== null;
	if (sc.modules.some((m) => m.script.some((it) => it[0] === 'defineElement' && threw(it[2])))) continue;
	add(id, sc, out);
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
	console.log(`${path.relative(root, outDir)}: up to date (${tests} tests)`);
} else {
	fs.rmSync(outDir, { recursive: true, force: true });
	for (const [f, text] of wanted) {
		fs.mkdirSync(path.dirname(path.join(outDir, f)), { recursive: true });
		fs.writeFileSync(path.join(outDir, f), text);
	}
	console.log(`${path.relative(root, outDir)}: ${tests} tests`);
}
