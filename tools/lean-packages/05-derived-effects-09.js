#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-05-derived-effects-09) for deriveds and the rune
 * calls of effects during server rendering (sec-derived-runtime-server, sec-effects-runtime-server,
 * sec-effect-root-runtime-server), from the Lean model of the package 05-derived-effects-09 (Annex D.7).
 * The command `ssr-deriveds` (SvelteSSR/Pkg05DerivedEffects09Command.lean) runs a program given as JSON
 * and gives its logs and texts; this script writes the same program as Svelte source.
 *
 * A program has a module script (code outside a render, and the functions `before` and `after`), an instance
 * script with a template, and an optional child component. The test calls `before`, renders the component,
 * calls `after`, and renders the component again. The derived functions log their calls only where the
 * number of calls is specified. The model runs each program with both choices for the exceptions of deriveds
 * (sec-annex-e-05-derived-effects), and the output must be the same.
 *
 * The tests whose names start with `defect-` have inputs for which svelte 5.59.2 is known to differ from the
 * specification (Annex F); they are listed in tests/adapters/reference.expected-failures.json.
 *
 *   node tools/lean-packages/05-derived-effects-09.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from './lib/exec-model.js';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '05-derived-effects-09';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} file name in OUT -> content */
const files = new Map();

/* ---------- programs: nodes are arrays [kind, ...] ---------- */

/** @typedef {any[]} N */
const UNDEF = ['lit', { undef: true }];
/** A literal, or a node as it is. @param {any} x @returns {N} */
const e = (x) => (Array.isArray(x) ? x : ['lit', x]);
/** @param {string} x @returns {N} */
const v = (x) => ['var', x];
/** @param {string} x @param {any} a @returns {N} */
const set = (x, a) => ['set', x, e(a)];
/** @param {any} a @returns {N} */
const log = (a) => ['log', e(a)];
/** @param {string} l @param {any} a a labelled log @returns {N} */
const say = (l, a) => log(add(l + ' ', a));
const OPS = ['+', '*', '-', '===', '<', 'typeof'];
/** @param {number} op @returns {(a: any, b: any) => N} */
const bin = (op) => (a, b) => ['bin', op, e(a), e(b)];
const add = bin(0), mul = bin(1), eq = bin(3), lt = bin(4);
/** @param {any} a @returns {N} */
const typeOf = (a) => ['bin', 5, e(a), UNDEF];
/** @param {any} c @param {any} a @param {any} b `c ? a : b` @returns {N} */
const cond = (c, a, b) => ['cond', e(c), e(a), e(b)];
/** An `if` statement. @param {any} c @param {...any} a @returns {N} */
const when = (c, ...a) => ['cond', e(c), body(a), UNDEF, 'if'];
/** @param {any} f @param {any} [a] @returns {N} */
const call = (f, a) => (a === undefined ? ['call', e(f), UNDEF] : ['call', e(f), e(a)]);
/** @param {any} a @returns {N} */
const thr = (a) => ['throw', e(a)];
/** @param {any} a @param {string} f @returns {N} */
const fld = (a, f) => ['fld', e(a), 'this.' + f];
/** @param {any} a @param {string} f @param {any} b @returns {N} */
const setFld = (a, f, b) => ['setFld', e(a), 'this.' + f, e(b)];
/** `try { a } catch (e) { b }`. @param {any[]} a @param {any[]} b @returns {N} */
const attempt = (a, b) => ['try', body(a), 'e', body(b)];
/** An arrow function with an expression as its body. @param {any} a @returns {N} */
const arrow = (a) => ['fn', e(a), 'expr'];
/** A function with statements; the value of the last one is returned. @param {...any} a @returns {N} */
const fn = (...a) => ['fn', body(a), 'block'];
/** @param {any} a @param {boolean} [pre] @returns {N} */
const effect = (a, pre = false) => ['effect', pre, e(a)];
/** @param {any} a @returns {N} */
const root = (a) => ['root', e(a)];
const TRACK = ['tracking'];

/* Declarations are statements; `body` nests what follows in them. */
/** @param {string} x @param {any} a */
const constant = (x, a) => ({ decl: 'letc', x, a: e(a) });
/** @param {string} x @param {any} a */
const state = (x, a) => ({ decl: 'letv', x, a: e(a) });
/** @param {string} x @param {any} a `let x = $derived(a)` */
const derived = (x, a) => ({ decl: 'letd', x, a: arrow(a) });
/** @param {string} x @param {any} f `let x = $derived.by(f)` */
const derivedBy = (x, f) => ({ decl: 'letd', x, a: f });
/**
 * A class; the fields declared in the constructor come last, as they are created last.
 * @param {string} x @param {any[]} fields @param {any[]} [ctor]
 */
const klass = (x, fields, ctor = []) => ({ decl: 'class', x, fields, ctor });
/** @param {string} x @returns {N} */
const create = (x) => ['call', ['var', x], UNDEF, 'new'];

/** @param {any[]} list @returns {N} */
function body(list) {
	if (list.length === 0) return UNDEF;
	const [s, ...rest] = list;
	if (Array.isArray(s) || typeof s !== 'object') return rest.length ? ['seq', e(s), body(rest)] : e(s);
	if (s.decl === 'class') {
		/** @param {any} f */
		const field = (f) => ({ ...f, x: 'this.' + f.x });
		return ['letc', s.x, ['fn', body([...s.fields, ...s.ctor].map(field).concat([['self']])), 'class', s], body(rest)];
	}
	return [s.decl, s.x, s.a, body(rest)];
}

/** The program as the input of the model: function bodies go to a table. @param {N} main */
function toModel(main) {
	/** @type {any[]} */
	const code = [];
	/** @param {any} n @returns {any} */
	const go = (n) => {
		if (!Array.isArray(n)) return n;
		switch (n[0]) {
			case 'lit': return n;
			case 'fn': { const i = code.push(null) - 1; code[i] = go(n[1]); return ['fn', i]; }
			case 'cond': case 'call': return n.slice(0, n[0] === 'cond' ? 4 : 3).map(go);
			default: return n.map(go);
		}
	};
	return { main: go(main), code };
}

/* ---------- Svelte source ---------- */

/** @param {string} s */
const indent = (s) => s.replace(/^(?=.)/gm, '\t');

/** @param {N} n @returns {string} */
function expr(n) {
	switch (n[0]) {
		case 'lit': return n[1] !== null && typeof n[1] === 'object' ? 'undefined' : typeof n[1] === 'string' ? `'${n[1]}'` : String(n[1]);
		case 'noop': return '() => {}';
		case 'var': return n[1];
		case 'set': return `${n[1]} = ${expr(n[2])}`;
		case 'fld': return `${paren(n[1])}.${n[2].slice(5)}`;
		case 'setFld': return `${paren(n[1])}.${n[2].slice(5)} = ${expr(n[3])}`;
		case 'bin': return n[1] === 5 ? `typeof ${paren(n[2])}` : `${paren(n[2])} ${OPS[n[1]]} ${paren(n[3])}`;
		case 'cond': return `${paren(n[1])} ? ${paren(n[2])} : ${paren(n[3])}`;
		case 'call': return `${n[3] ? 'new ' : ''}${paren(n[1])}(${n[2] === UNDEF ? '' : expr(n[2])})`;
		case 'log': return `console.log(${expr(n[1])})`;
		case 'tracking': return '$effect.tracking()';
		case 'effect': return `$effect${n[1] ? '.pre' : ''}(${expr(n[2])})`;
		case 'root': return `$effect.root(${expr(n[1])})`;
		case 'fn': {
			const p = JSON.stringify(n[1]).includes('["var","p"]') ? '(p)' : '()';
			return n[2] === 'expr' ? `${p} => ${expr(n[1])}` : `${p} => {\n${indent(statements(n[1], true))}\n}`;
		}
		default: throw new Error(`not an expression: ${n[0]}`);
	}
}
/** @param {N} n */
const paren = (n) => (['bin', 'cond', 'set', 'setFld', 'fn', 'noop'].includes(n[0]) ? `(${expr(n)})` : expr(n));

/** The initializer of a declaration. @param {any} s */
function init(s) {
	if (s.decl === 'letc' || s[0] === 'letc') return expr(s.a);
	if (s.decl === 'letv') return `$state(${expr(s.a)})`;
	return s.a[0] === 'fn' && s.a[2] === 'expr' ? `$derived(${expr(s.a[1])})` : `$derived.by(${expr(s.a)})`;
}

/** @param {any} s @returns {string} */
function classSource(s) {
	const lines = s.fields.map((/** @type {any} */ f) => `${f.x} = ${init(f)};`);
	if (s.ctor.length) lines.push(`constructor() {\n${indent(s.ctor.map((/** @type {any} */ f) => `this.${f.x} = ${init(f)};`).join('\n'))}\n}`);
	return `class ${s.x} {\n${indent(lines.join('\n'))}\n}`;
}

/** Statements; with `ret`, the value of the last one is returned. @param {N} n @param {boolean} [ret] @returns {string} */
function statements(n, ret = false) {
	switch (n[0]) {
		case 'seq': return `${statements(n[1])}\n${statements(n[2], ret)}`;
		case 'letc': case 'letv': case 'letd': {
			const first = n[2][0] === 'fn' && n[2][2] === 'class' ? classSource(n[2][3]) : `${n[0] === 'letc' ? 'const' : 'let'} ${n[1]} = ${init({ decl: n[0], a: n[2] })};`;
			const rest = statements(n[3], ret);
			return rest ? `${first}\n${rest}` : first;
		}
		case 'throw': return `throw ${expr(n[1])};`;
		case 'try': return `try {\n${indent(statements(n[1], ret))}\n} catch (${n[2]}) {\n${indent(statements(n[3], ret))}\n}`;
		case 'cond': if (n[4]) return `if (${expr(n[1])}) {\n${indent(statements(n[2], ret))}\n}`; break;
		case 'text': case 'comp': return '';
	}
	if (n === UNDEF) return '';
	return `${ret && !['log', 'effect', 'set', 'setFld'].includes(n[0]) ? 'return ' : ''}${expr(n)};`;
}

/**
 * A text `[{a}]` of the template, for a value that is not undefined or null: the text is that of `'[' + a + ']'`.
 * @param {any} a @returns {N}
 */
const tpl = (a) => ['text', add(add('[', a), ']'), e(a)];
/** The child component with the prop `p`. @param {any} a @returns {N} */
const child = (a) => ['child', e(a)];

/* ---------- tests ---------- */

/** @param {N} main @returns {{ logs: any[], text: string }} */
function model(main) {
	const { main: m, code } = toModel(main);
	const results = [false, true].map((keepExc) =>
		execFileSync(BIN, ['ssr-deriveds'], { input: JSON.stringify({ main: m, code, keepExc }), encoding: 'utf8', timeout: 20000 }));
	if (results[0] !== results[1]) throw new Error(`the output depends on an implementation-defined choice:\n${results.join('')}`);
	const out = JSON.parse(results[0]);
	if (out.result !== 'ok') throw new Error(`ssr-deriveds: ${results[0]}`);
	const logs = out.out.filter((/** @type {any} */ x) => x[0] === 'log').map((/** @type {any} */ x) => x[1]);
	return { logs, text: out.out.filter((/** @type {any} */ x) => x[0] === 'text').map((/** @type {any} */ x) => x[1]).join('') };
}

const NOTE = `Generated by tools/lean-packages/${KEY}.js. Do not edit.`;

/**
 * @param {string} name @param {string[]} spec @param {string} description
 * @param {{ module?: any[], before?: any[], after?: any[], script?: any[], template?: N[], child?: { script?: any[], template?: N[] } }} p
 */
function test(name, spec, description, p) {
	const childFn = p.child && fn(...(p.child.script ?? []), ...(p.child.template ?? []).map((t) => ['text', t[1]]));
	const app = fn(...(p.script ?? []), ...(p.template ?? []).map((t) => (t[0] === 'child' ? ['comp', childFn, t[1]] : ['text', t[1]])));
	const comp = ['comp', app, UNDEF];
	const main = body([...(p.module ?? []), ...(p.before ?? []), comp, ...(p.after ?? []), ...(p.after ? [comp] : [])]);
	const { logs, text } = model(main);

	/** @param {any[]} list */
	const code = (list) => indent(statements(body(list)));
	/** @param {N[]} [list] */
	const html = (list = []) => list.map((t) => (t[0] === 'child' ? `<Child p={${expr(t[1])}} />` : `<p>[{${expr(t[2])}}]</p>`)).join('\n');
	/** @param {string} f @param {any[]} [list] */
	const exported = (f, list = []) => `export function ${f}() {\n${code(list)}\n}`;
	const moduleScript = [code(p.module ?? []), indent(exported('before', p.before)), indent(exported('after', p.after))].filter(Boolean).join('\n\n');
	const script = [p.child ? "\timport Child from './Child.svelte';\n" : '', code(p.script ?? [])].filter(Boolean).join('\n');
	files.set(`${name}/App.svelte`, `<!-- ${NOTE} -->\n<script module>\n${moduleScript}\n</script>\n\n<script>\n${script}\n</script>\n\n${html(p.template)}\n`.replace(/\{\n\n\t\}/g, '{}'));
	if (p.child) files.set(`${name}/Child.svelte`, `<!-- ${NOTE} -->\n<script>\n\tlet { p } = $props();\n${code(p.child.script ?? [])}\n</script>\n\n${html(p.child.template)}\n`);
	files.set(`${name}/main.svelte.js`, `// ${NOTE}
import { render } from 'svelte/server';
import App, { before, after } from './App.svelte';

const text = () => render(App).body.replace(/<!--.*?-->|<[^>]*>|\\s+/g, '');

export function run() {
	before();
	${p.after ? 'const first = text();\n\tafter();\n\treturn first + text();' : 'return text();'}
}
`);
	/** @param {any} x */
	const js = (x) => (x !== null && typeof x === 'object' ? 'undefined' : JSON.stringify(x));
	files.set(`${name}/test.js`, `// ${NOTE}
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(description)},
	kind: 'runtime',
	modes: ['server'],
	testServer({ assert, module, logs }) {
		assert.equal(module.run(), ${JSON.stringify(text.replace(/\s+/g, ''))});
		assert.deepEqual(logs, [${logs.map(js).join(', ')}]);
	}
});
`);
}

/* ----- deriveds of a render ----- */

test('memo', ['derived.server', 'derived.server.memo'],
	'a derived of a component is evaluated at its first read, with the values of that time, and once in each render; one that is never read is not evaluated',
	{
		script: [
			state('n', 1),
			derivedBy('d', fn(log('eval d'), mul(v('n'), 2))),
			derivedBy('never', fn(log('eval never'), v('n'))),
			set('n', 5),
			log('script'),
			say('d', v('d')),
			set('n', 7),
			say('d', v('d'))
		],
		after: [log('after')],
		template: [tpl(v('d')), tpl(v('n'))]
	});

test('memo-graph', ['derived.server', 'derived.server.memo'],
	'a derived that reads a derived evaluated before gets its first value, and the current values of the state; a derived read by two others is evaluated once',
	{
		script: [
			state('n', 1),
			state('m', 10),
			derivedBy('a', fn(log('eval a'), mul(v('n'), 2))),
			derivedBy('b', fn(log('eval b'), add(v('a'), v('m')))),
			derivedBy('c', fn(log('eval c'), add(add(v('b'), v('a')), v('n')))),
			say('a', v('a')),
			set('n', 3),
			set('m', 20),
			say('c', v('c')),
			set('m', 30),
			say('b', v('b'))
		],
		template: [tpl(v('c')), tpl(v('a'))]
	});

test('memo-undefined', ['derived.server.memo'],
	'undefined and null are values like others: a derived that returned one is not evaluated again',
	{
		script: [
			state('n', 0),
			derivedBy('u', fn(log('eval u'), cond(eq(v('n'), 0), UNDEF, v('n')))),
			derivedBy('z', fn(log('eval z'), cond(eq(v('n'), 0), null, v('n')))),
			log(v('u')), log(v('z')),
			set('n', 1),
			log(v('u')), log(v('z'))
		]
	});

test('memo-child', ['derived.server', 'derived.server.memo'],
	'a derived read first by a child component through a function is evaluated there, once; the derived of the child has its own value in each instance',
	{
		script: [
			state('n', 1),
			derivedBy('d', fn(log('eval parent'), mul(v('n'), 2))),
			constant('get', fn(set('n', add(v('n'), 1)), v('d'))),
			set('n', 4)
		],
		template: [child(v('get')), tpl(v('d')), child(v('get')), tpl(v('n'))],
		child: {
			script: [
				state('k', 0),
				constant('get', v('p')),
				derivedBy('own', fn(log('eval child'), add(call(v('get')), v('k')))),
				set('k', 100),
				say('own', v('own')),
				set('k', 200)
			],
			template: [tpl(v('own'))]
		}
	});

/** The three forms of a derived field. @param {any} s the state read by the fields */
const FIELDS = () => klass('Box',
	[
		state('n', 1),
		derivedBy('pub', fn(log('eval pub'), mul(v('this.n'), 2))),
		derivedBy('#priv', fn(log('eval priv'), mul(v('this.n'), 3))),
		constant('priv', arrow(v('this.#priv'))),
		constant('setPriv', arrow(set('this.#priv', v('p'))))
	],
	[derivedBy('ctor', fn(log('eval ctor'), mul(v('this.n'), 4)))]);

test('memo-fields', ['derived.server', 'derived.server.memo'],
	'public and private derived fields, and fields declared in the constructor, are evaluated at their first read and once for each instance',
	{
		script: [
			FIELDS(),
			constant('a', create('Box')),
			constant('b', create('Box')),
			setFld(v('a'), 'n', 5),
			log(fld(v('a'), 'pub')), log(call(fld(v('a'), 'priv'))), log(fld(v('a'), 'ctor')),
			setFld(v('a'), 'n', 6),
			log(fld(v('a'), 'pub')), log(call(fld(v('a'), 'priv'))), log(fld(v('a'), 'ctor')),
			log(fld(v('b'), 'pub'))
		]
	});

/* ----- where a derived is created ----- */

test('outside', ['derived.server.outside-render', 'derived.server.memo', 'derived.server'],
	'a derived of a module gives the value for the current state at every read: before, during, after and between renders, also through another derived of the module; a derived of the component that reads it keeps its first value',
	{
		module: [
			state('n', 1),
			derived('d', mul(v('n'), 2)),
			derived('e2', add(v('d'), v('n')))
		],
		before: [say('d', v('d')), set('n', 2), say('d', v('d')), say('e', v('e2'))],
		script: [
			derivedBy('own', fn(log('eval own'), add(v('e2'), 1))),
			say('e', v('e2')),
			say('own', v('own')),
			set('n', add(v('n'), 1)),
			say('d', v('d')),
			say('e', v('e2')),
			say('own', v('own'))
		],
		template: [tpl(v('d')), tpl(v('own'))],
		after: [say('e', v('e2')), set('n', 10), say('e', v('e2'))]
	});

test('created-by-function', ['derived.server.memo', 'derived.server.outside-render'],
	'whether a derived is evaluated once depends on when it is created, not on where its declaration is: a function of the module creates it during a render and outside',
	{
		module: [
			state('n', 1),
			constant('make', fn(derived('d', mul(v('n'), 2)), arrow(v('d')))),
			klass('Item', [derived('d', mul(v('n'), 3))])
		],
		before: [
			constant('get', call(v('make'))), constant('item', create('Item')),
			log(call(v('get'))), log(fld(v('item'), 'd')),
			set('n', 2),
			log(call(v('get'))), log(fld(v('item'), 'd'))
		],
		script: [
			constant('get', call(v('make'))), constant('item', create('Item')),
			log(call(v('get'))), log(fld(v('item'), 'd')),
			set('n', add(v('n'), 1)),
			log(call(v('get'))), log(fld(v('item'), 'd'))
		],
		template: [tpl(call(v('get')))]
	});

test('outside-local', ['derived.server.outside-render', 'derived.server.memo', 'derived.server'],
	'the function of a derived of a module that declares a state and a derived itself is called with the current state; its own derived is created by each call, during a render or outside',
	{
		module: [
			state('n', 1),
			derivedBy('d', fn(
				state('i', v('n')),
				derived('twice', mul(v('i'), 2)),
				constant('first', v('twice')),
				set('i', add(v('i'), 1)),
				add(add(v('first'), ' '), v('twice'))
			))
		],
		before: [log(v('d')), set('n', 5), log(v('d'))],
		script: [log(v('d')), set('n', 7), log(v('d'))],
		template: [tpl(v('d'))],
		after: [log(v('d')), set('n', 20)]
	});

/* ----- exceptions ----- */

/** @param {any} a @returns {N} */
const tried = (a) => attempt([say('value', a)], [say('threw', v('e'))]);

test('error', ['derived.server.error'],
	'each read of a derived whose function throws throws the same value while the values that it reads are unchanged, also through another derived, and after writes to other state; the first normal evaluation or assignment ends it',
	{
		module: [
			state('m', 1),
			derivedBy('outer', fn(when(lt(v('m'), 5), thr(add('m', v('m')))), v('m')))
		],
		before: [tried(v('outer')), tried(v('outer')), set('m', 2), tried(v('outer')), set('m', 6), tried(v('outer')), set('m', 1)],
		script: [
			state('n', 1),
			state('other', 0),
			derivedBy('a', fn(when(lt(v('n'), 5), thr(add('n', v('n')))), v('n'))),
			derived('b', add(v('a'), 1)),
			tried(v('b')), tried(v('a')),
			set('other', 1),
			tried(v('a')), tried(v('b')), tried(v('b')),
			set('a', 7),
			tried(v('a')), tried(v('a')),
			tried(v('outer'))
		],
		template: [tpl(v('a')), tpl(v('other'))]
	});

test('error-writes', ['derived.server.error'],
	'the exception comes again also when the function declares variables, creates objects and deriveds, and writes state that it does not read',
	{
		module: [
			state('m', 0),
			state('base', 2),
			klass('Pair', [state('x', 1), derived('y', add(v('this.x'), v('base')))])
		],
		script: [
			state('n', 1),
			derivedBy('d', fn(
				state('i', v('n')),
				set('i', add(v('i'), 1)),
				constant('pair', create('Pair')),
				setFld(v('pair'), 'x', v('i')),
				derived('inner', mul(fld(v('pair'), 'y'), 10)),
				set('m', v('inner')),
				when(lt(v('i'), 5), thr(add('inner ', v('inner')))),
				v('i')
			)),
			tried(v('d')), say('m', v('m')),
			set('m', 0),
			tried(v('d')), tried(v('d'))
		],
		template: [tpl(v('n'))]
	});

test('error-caught', ['derived.server', 'derived.server.memo', 'derived.server.error'],
	'a derived that catches the exception of another derived completes normally, and its value is kept',
	{
		script: [
			state('n', 1),
			derived('bad', call(fn(thr(add('n', v('n')))))),
			derivedBy('safe', fn(log('eval safe'), attempt([v('bad')], [add('caught ', v('e'))]))),
			log(v('safe')), set('n', 2), log(v('safe'))
		],
		template: [tpl(typeOf(v('safe')))]
	});

/* ----- assignments ----- */

test('override', ['derived.server.override', 'derived.server'],
	'an assigned value is given by every later read, whatever is written to the state that the derived reads, until the next assignment; assigning before the first read means no evaluation; a derived evaluated later reads the assigned value',
	{
		script: [
			state('n', 1),
			derivedBy('d', fn(log('eval d'), mul(v('n'), 2))),
			derivedBy('unread', fn(log('eval unread'), v('n'))),
			derivedBy('of', fn(log('eval of'), add(v('d'), v('unread')))),
			set('unread', 0),
			log(v('unread')),
			log(v('d')),
			set('d', 50),
			set('n', 2),
			log(v('d')),
			log(v('of')),
			set('d', add(v('d'), 1)),
			set('n', 3),
			log(v('d')), log(v('of')), log(v('unread')),
			set('d', false),
			log(v('d')),
			set('d', '')
		],
		template: [tpl(add('d', v('d'))), child(arrow(set('d', 60))), tpl(v('d'))],
		child: { template: [tpl(call(v('p')))] }
	});

test('override-fields', ['derived.server.override'],
	'assignments to derived fields, from outside and inside the class, set the value of the field of that instance only',
	{
		script: [
			FIELDS(),
			constant('a', create('Box')),
			constant('b', create('Box')),
			setFld(v('a'), 'pub', 0),
			call(fld(v('a'), 'setPriv'), 7),
			setFld(v('a'), 'ctor', 8),
			setFld(v('a'), 'n', 9),
			log(fld(v('a'), 'pub')), log(call(fld(v('a'), 'priv'))), log(fld(v('a'), 'ctor')),
			log(fld(v('b'), 'pub')), log(call(fld(v('b'), 'priv'))), log(fld(v('b'), 'ctor'))
		]
	});

test('defect-override-nullish', ['derived.server.override'],
	'undefined and null are assigned values like others',
	{
		script: [
			state('n', 1),
			derived('u', mul(v('n'), 2)),
			derived('z', mul(v('n'), 3)),
			log(v('u')),
			set('u', UNDEF), set('z', null),
			log(v('u')), log(v('z')),
			set('n', 2),
			log(v('u')), log(v('z')),
			set('u', 4),
			log(v('u'))
		]
	});

/* ----- effects ----- */

/** A function that logs its name when it is called, and returns a function that logs too, and returns a teardown function. */
const MAKE = constant('make', fn(log(add('make ', v('p'))), fn(log('effect'), fn(log('teardown')))));

test('effect', ['effect.server', 'effect.server.arguments'],
	'neither the argument of $effect and $effect.pre, nor the effect function, nor its teardown function is evaluated: in the script, in a function, a class, a derived and a child component',
	{
		module: [
			MAKE,
			constant('use', fn(log('use'), effect(call(v('make'), 'function')), effect(call(v('make'), 'function pre'), true), 1)),
			klass('Timer', [constant('id', call(v('use')))])
		],
		script: [
			state('n', 1),
			constant('named', fn(log('named'), fn(log('named teardown')))),
			effect(v('named')),
			effect(v('named'), true),
			effect(call(v('make'), 'script')),
			effect(call(v('make'), 'pre'), true),
			effect(fn(set('n', 2), log('inline'))),
			effect(fn(set('n', 3)), true),
			call(v('use')),
			constant('t', create('Timer')),
			derivedBy('d', fn(log('eval d'), effect(call(v('make'), 'derived')), add(v('n'), fld(v('t'), 'id')))),
			log(v('d'))
		],
		template: [child(v('make')), tpl(v('d')), tpl(v('n'))],
		child: { script: [effect(call(v('p'), 'child')), effect(call(v('p'), 'child pre'), true), log('child')], template: [tpl(1)] }
	});

test('effect-root', ['effect.root.server', 'effect.server.arguments', 'effect.server'],
	'$effect.root gives a function that does nothing and returns undefined, and its argument is not evaluated, at every position: a statement, an initializer, an operand, an argument, a callee, a branch, a returned value, a field, a derived, a template, a module',
	{
		module: [
			MAKE,
			constant('top', root(call(v('make'), 'module'))),
			constant('create', arrow(root(call(v('make'), 'returned')))),
			constant('show', fn(log(typeOf(v('p'))), log(call(v('p'))), v('p'))),
			klass('Host', [constant('stop', root(call(v('make'), 'field')))])
		],
		before: [
			root(call(v('make'), 'before')),
			call(v('show'), v('top')),
			call(v('show'), call(v('create')))
		],
		script: [
			state('n', 0),
			root(call(v('make'), 'statement')),
			constant('stop', root(fn(set('n', 1), log('root'), effect(fn(log('nested'))), fn(log('root teardown'))))),
			log(call(v('stop'))), log(call(v('stop'))),
			call(v('show'), root(call(v('make'), 'argument'))),
			log(call(root(call(v('make'), 'callee')))),
			log(typeOf(root(call(v('make'), 'operand')))),
			call(v('show'), cond(eq(v('n'), 0), root(call(v('make'), 'branch')), 'n was written')),
			call(v('show'), call(v('create'))),
			call(v('show'), fld(create('Host'), 'stop')),
			derived('d', root(call(v('make'), 'derived'))),
			call(v('show'), v('d'))
		],
		template: [tpl(typeOf(root(call(v('make'), 'template')))), tpl(v('n'))]
	});

test('tracking', ['effect.server'],
	'$effect.tracking() is false everywhere: in a module, a function, the script, a derived, the template and a child component',
	{
		module: [constant('top', TRACK), constant('ask', arrow(TRACK)), derived('md', TRACK)],
		before: [log(v('top')), log(TRACK), log(call(v('ask'))), log(v('md'))],
		script: [
			log(TRACK), log(call(v('ask'))), log(v('md')),
			derived('d', cond(TRACK, 'tracked', 'untracked')),
			derived('viaCall', call(v('ask'))),
			log(v('d')), log(v('viaCall'))
		],
		template: [tpl(TRACK), tpl(call(v('ask'))), child(v('ask'))],
		child: { script: [log(call(v('p')))], template: [tpl(TRACK), tpl(call(v('p')))] }
	});

/* ---------- write or compare ---------- */

/** @param {string} dir @returns {string[]} */
const list = (dir) => fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((x) => x.isFile()).map((x) => path.relative(dir, path.join(x.parentPath, x.name))) : [];

if (check) {
	const problems = [];
	for (const [file, content] of files) {
		const p = path.join(OUT, file);
		if (!fs.existsSync(p)) problems.push(`missing: ${file}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${file}`);
	}
	for (const file of list(OUT)) if (!files.has(file)) problems.push(`extra: ${file}`);
	if (problems.length) {
		console.error(`${path.relative(ROOT, OUT)}:\n  ${problems.join('\n  ')}\nRun: node tools/lean-packages/${KEY}.js`);
		process.exit(1);
	}
	console.log(`${path.relative(ROOT, OUT)} is up to date (${files.size} files)`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [file, content] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, file)), { recursive: true });
		fs.writeFileSync(path.join(OUT, file), content);
	}
	console.log(`wrote ${files.size} files to ${path.relative(ROOT, OUT)}`);
}
