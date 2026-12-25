#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-04-state-05) for state variables, state equality
 * and raw state (sec-state-runtime-client, sec-state-equality, sec-state-raw) from the Lean model
 * (formal/lean/SvelteReactivity/Pkg04State05*.lean, `svelte-model pkg-04-state-05`, whose definitions
 * the theorems of the package are about).
 *
 * A case is a program: a setup that declares the variables, functions, user effects, and event
 * handlers, each followed by `flushSync()`. The generator prints it as a module and as the input of the
 * model, and the test compares everything that the program prints.
 *
 * - init-*, var-*: initial values and `var` declarations (state.decl.initial-value, state.decl.var-hoisting);
 * - assign-*, logical-*, compound-*: assignments (state.decl.write, state.decl.assignment-value,
 *   state.decl.logical-assignment, state.decl.compound);
 * - pattern-*: destructuring (state.decl.destructuring, state.decl.destructuring-assignment);
 * - for-*: heads of `for` statements (state.decl.for-head). The reference has a defect on the client
 *   (sec-annex-f-for-heads): that test is an expected failure, and the same program runs on the server,
 *   with one name and with a pattern in the head;
 * - equality-*, raw-*, const-*: state.equality.strict, state.raw.*, state.decl.const.
 *
 * Not generated, because the reference has a defect listed in Annex F: patterns with a rest element, and
 * array patterns over a string (state.decl.destructuring). Not generated either, because the result is
 * implementation-defined (Annex E): an assignment to a `var` state variable before its declarator.
 *
 *   node tools/lean-packages/04-state-05.js [--check]
 *
 * The mutating methods of arrays (`method`) are given to the model as the [[Set]] and [[Delete]] that
 * ECMA-262 performs on the array of the test.
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const MODEL = process.env.SVELTE_MODEL ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-04-state-05');
const check = process.argv.includes('--check');

/** @param {any} program @returns {any[]} */
const model = (program) => {
	const input = JSON.stringify({ ...program, inner: Object.keys(program.inner).map(Number) }, (_, v) => v?.method?.[1] ?? v);
	const res = JSON.parse(execFileSync(MODEL, ['pkg-04-state-05'], { input, maxBuffer: 1 << 28 }).toString());
	if (res.error) throw new Error(res.error);
	return res.log;
};

// ---- expressions ---------------------------------------------------------------------------------
/** @typedef {any} E */
const lit = (/** @type {any} */ x) => ({ lit: x });
const NaN_ = { nan: true };
const NEG0 = { nzero: true };
const g = (/** @type {number} */ n) => ({ g: n });
const l = (/** @type {number} */ n) => ({ l: n });
const rd = (/** @type {any} */ x) => ({ read: x });
const prop = (/** @type {E} */ e, /** @type {any[]} */ ...ks) => ks.reduce((o, k) => ({ prop: [o, k] }), e);
const setProp = (/** @type {E} */ o, /** @type {any} */ k, /** @type {E} */ v) => ({ setProp: [o, k, v] });
const del = (/** @type {E} */ o, /** @type {any} */ k) => ({ del: [o, k] });
/** A call of a method, as source, and what it performs, for the model. @param {string} source @param {E[]} es */
const method = (source, ...es) => ({ method: [source, seq(...es)] });
const push = (/** @type {E} */ o, /** @type {E} */ v) => ({ push: [o, v] });
const asg = (/** @type {any} */ x, /** @type {E} */ e) => ({ asg: [x, e] });
const comp = (/** @type {any} */ x, /** @type {string} */ op, /** @type {E} */ e) => ({ comp: [x, op, e] });
const logic = (/** @type {any} */ x, /** @type {string} */ op, /** @type {E} */ e) => ({ logic: [x, op, e] });
const upd = (/** @type {any} */ x, /** @type {string} */ op, /** @type {boolean} */ pre) => ({ upd: [x, op, pre] });
const asgPat = (/** @type {any} */ p, /** @type {E} */ e) => ({ asgPat: [p, e] });
const decl = (/** @type {any} */ x, /** @type {E} */ e) => ({ decl: [x, e] });
const decl0 = (/** @type {any} */ x) => ({ decl0: x });
const declPat = (/** @type {any} */ p, /** @type {E} */ e) => ({ declPat: [p, e] });
const seq = (/** @type {E[]} */ ...es) => ({ seq: es });
const bin = (/** @type {string} */ op, /** @type {E} */ a, /** @type {E} */ b) => ({ bin: [op, a, b] });
const pair = (/** @type {E} */ a, /** @type {E} */ b) => bin('pair', a, b);
const same = (/** @type {E} */ a, /** @type {E} */ b) => bin('===', a, b);
const call = (/** @type {number} */ f) => ({ call: f });
const print = (/** @type {E[]} */ ...es) => ({ print: es });
const attempt = (/** @type {E} */ e) => ({ attempt: e });
const derived = (/** @type {E} */ e) => ({ derived: e });
const untrack = (/** @type {E} */ e) => ({ untrack: e });
const say = (/** @type {string} */ s) => print(lit(s));

const nm = (/** @type {any} */ x) => ('g' in x ? 'xyzuvw'[x.g] : 'ab'[x.l]);
const member = (/** @type {any} */ k) => (typeof k === 'number' ? `[${k}]` : `.${k}`);

/** A pattern as source. @param {any} p @returns {string} */
const pat = (p) =>
	p.obj
		? `{ ${p.obj.map((/** @type {any[]} */ [k, q, d]) => `${k}: ${pat(q)}${d ? ` = ${js(d)}` : ''}`).join(', ')} }`
		: p.arr
			? `[${p.arr.map(pat).join(', ')}]`
			: nm(p);

/** The names of a pattern. @param {any} p @returns {any[]} */
const names = (p) => (p.obj ? p.obj.flatMap((/** @type {any[]} */ q) => names(q[1])) : p.arr ? p.arr.flatMap(names) : [p]);

/** The raw variables and the keyword of the declarations of the case that is printed.
 * @type {{ raw: string[], keyword: (x: string) => string }} */
let ctx;

/** The rune of a declaration. @param {any[]} xs */
const rune = (xs) => {
	const raws = xs.map((x) => ctx.raw.includes(nm(x)));
	if (new Set(raws).size > 1) throw new Error('a declaration has one rune');
	return raws[0] ? '$state.raw' : '$state';
};

/** An expression as source. @param {E} e @returns {string} */
function js(e) {
	const [op] = Object.keys(e);
	const a = e[op];
	switch (op) {
		case 'lit':
			return JSON.stringify(a);
		case 'nan':
			return 'NaN';
		case 'nzero':
			return '-0';
		case 'undef':
			return 'undefined';
		case 'read':
			return nm(a);
		case 'prop':
			return js(a[0]) + member(a[1]);
		case 'setProp':
			return `(${js(a[0])}${member(a[1])} = ${js(a[2])})`;
		case 'del':
			return `delete ${js(a[0])}${member(a[1])}`;
		case 'method':
			return a[0];
		case 'push':
			return `${js(a[0])}.push(${js(a[1])})`;
		case 'asg':
			return `(${nm(a[0])} = ${js(a[1])})`;
		case 'comp':
		case 'logic':
			return `(${nm(a[0])} ${a[1]}= ${js(a[2])})`;
		case 'upd':
			return a[2] ? `(${a[1]}${nm(a[0])})` : `(${nm(a[0])}${a[1]})`;
		case 'asgPat':
			return `(${pat(a[0])} = ${js(a[1])})`;
		case 'bin':
			return a[0] === 'pair' ? `[${js(a[1])}, ${js(a[2])}]` : `(${js(a[1])} ${a[0]} ${js(a[2])})`;
		case 'call':
			return `f${a}()`;
		case 'print':
			return `print(${a.map(js).join(', ')})`;
		case 'seq':
			return `(${a.map(js).join(', ')})`;
		case 'derived':
			return `derived(() => ${js(a)})`;
		case 'attempt':
			return `attempt(() => ${js(a)})`;
		case 'untrack':
			return `untrack(() => ${js(a)})`;
		default:
			throw new Error(`not an expression: ${op}`);
	}
}

/** A statement as lines of source. @param {E} e @returns {string[]} */
function stmt(e) {
	const [op] = Object.keys(e);
	const a = e[op];
	const block = (/** @type {E} */ x) => stmt(x).map((s) => '\t' + s);
	switch (op) {
		case 'seq':
			return a.flatMap(stmt);
		case 'decl':
			return [`${ctx.keyword(nm(a[0]))} ${nm(a[0])} = ${rune([a[0]])}(${js(a[1])});`];
		case 'decl0':
			return [`${ctx.keyword(nm(a))} ${nm(a)} = ${rune([a])}();`];
		case 'declPat': {
			const xs = names(a[0]);
			return [`${ctx.keyword(nm(xs[0]))} ${pat(a[0])} = ${rune(xs)}(${js(a[1])});`];
		}
		case 'forOf':
		case 'forIn':
			return [`for (${pat(a[0])} ${op === 'forOf' ? 'of' : 'in'} ${js(a[1])}) {`, ...block(a[2]), '}'];
		case 'ite':
			return [`if (${js(a[0])}) {`, ...block(a[1]), '} else {', ...block(a[2]), '}'];
		case 'asgPat':
			return [js(e) + ';'];
		default: {
			// without the parentheses of the expression
			const text = js(e);
			return [(text.startsWith('(') && op in { asg: 1, comp: 1, logic: 1, upd: 1, setProp: 1 } ? text.slice(1, -1) : text) + ';'];
		}
	}
}

/** The module of a program. @param {any} program @param {string} keyword */
function source(program, keyword) {
	ctx = { raw: program.raw.map(nm), keyword: () => keyword };
	const indent = (/** @type {string[]} */ ls, /** @type {number} */ n) => ls.map((s) => '\t'.repeat(n) + s + '\n').join('');
	const uses = (/** @type {string} */ s) => JSON.stringify(program).includes(`"${s}"`);
	let out = `// ${MARK}
import { flushSync${uses('untrack') ? ', untrack' : ''} } from 'svelte';

/** @param {any[]} log */
export function run(log) {
	const print = (...xs) => log.push(...xs.map(show));
`;
	// a function returns the value of its last expression; the functions declared in it come first
	const fn = (/** @type {number} */ k) => {
		const es = program.fns[k].seq ?? [program.fns[k]];
		const inner = Object.keys(program.inner).filter((c) => program.inner[c] === k).flatMap((c) => fn(Number(c)));
		/** @type {string[]} */
		const body = [...inner, ...es.slice(0, -1).flatMap(stmt), `return ${js(es.at(-1))};`];
		return [`function f${k}() {`, ...body.map((s) => '\t' + s), '}'];
	};
	program.fns.forEach((/** @type {E} */ _, /** @type {number} */ k) => {
		if (!(k in program.inner)) out += indent(fn(k), 1);
	});
	out += indent(stmt(program.setup), 1);
	if (program.effects.length > 0) {
		out += '	const stop = $effect.root(() => {\n';
		for (const e of program.effects) out += `		$effect(() => {\n${indent(stmt(e), 3)}		});\n`;
		out += '	});\n';
	}
	out += `	log.push({ op: 0 });\n	flushSync();\n`;
	program.ops.forEach((/** @type {E} */ e, /** @type {number} */ k) => {
		out += `	log.push({ op: ${k + 1} });\n${indent(stmt(e), 1)}	flushSync();\n`;
	});
	if (program.effects.length > 0) out += '	stop();\n';
	out += `}

const show = (x) => (x === undefined ? 'undefined' : Number.isNaN(x) ? 'NaN' : Object.is(x, -0) ? '-0' : Object(x) === x ? '[object]' : x);
`;
	if (uses('attempt')) {
		out += `/** The value of an expression, or the code of the exception that it throws. */
function attempt(fn) {
	try {
		return fn();
	} catch (e) {
		return e instanceof TypeError ? 'TypeError' : /[a-z]+(_[a-z]+)+/.exec(e.message)[0];
	}
}
`;
	}
	if (uses('derived')) {
		out += `function derived(fn) {
	const d = $derived.by(fn);
	return d;
}
`;
	}
	return out;
}

// ---- cases -----------------------------------------------------------------------------------------
const MARK = 'Generated by tools/lean-packages/04-state-05.js';

/** @type {Array<{ name: string, spec: string[], description: string, program: any, keyword: string, mode: string }>} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} description
 *  @param {{ raw?: any[], fns?: E[], inner?: Record<number, number>, setup: E[], effects?: E[], ops?: E[], keyword?: string, mode?: string }} p */
function add(name, spec, description, { raw = [], fns = [], inner = {}, setup, effects = [], ops = [], keyword = 'let', mode = 'client' }) {
	cases.push({ name, spec: spec.map((s) => 'state.' + s), description, program: { raw, fns, inner, setup: seq(...setup), effects, ops }, keyword, mode });
}
const [x, y, z, u] = [0, 1, 2, 3].map(g);
const [a, b] = [0, 1].map(l);
const X = rd(x);
const Y = rd(y);
const Z = rd(z);
const U = rd(u);

add('init-values', ['decl.initial-value', 'raw.no-proxy', 'decl.write'], 'the first value of a variable is its argument, or undefined; an object is a state proxy for $state and the object itself for $state.raw', {
	raw: [u],
	fns: [seq(decl0(a), print(rd(a)), asg(a, lit(1)), rd(a))],
	setup: [decl0(x), decl(y, lit('s')), decl(z, lit({ n: 1 })), decl(u, lit({ n: 1 }))],
	effects: [print(X, Y, prop(Z, 'n'), prop(U, 'n'))],
	ops: [seq(setProp(U, 'n', lit(2)), print(prop(U, 'n'))), setProp(Z, 'n', lit(3)), seq(asg(x, lit(1)), asg(y, NaN_)), seq(print(call(0)), print(call(0)))]
});

add('var-hoisting', ['decl.var-hoisting'], 'a var state variable is undefined before its declarator, read directly and by a function; afterwards the function reads and writes it, and an effect that uses the function depends on it', {
	keyword: 'var',
	fns: [X, comp(x, '+', lit(1))],
	setup: [print(X, call(0)), decl(x, lit(5)), print(X, call(0)), print(call(1))],
	effects: [print(call(0))],
	ops: [asg(x, lit(9)), call(1)]
});
add('var-hoisting-call', ['decl.var-hoisting'], 'a var state variable of a function is undefined before its declarator in each call, also in a nested call after its declaration in the caller', {
	keyword: 'var',
	fns: [seq(print(rd(a)), decl(a, lit({ n: 1 })), print(prop(rd(a), 'n')), call(1), asg(a, lit(7)), rd(a)), seq(print(rd(a), rd(b)), decl(a, lit(2)), decl(b, lit(3)), bin('+', rd(a), rd(b)))],
	setup: [print(call(0)), print(call(0))]
});
add('var-hoisting-inner', ['decl.var-hoisting', 'decl.write'], 'a var state variable of a function, read and written by functions that are declared in it: undefined before its declarator in each call, and the variable of that call afterwards', {
	keyword: 'var',
	fns: [seq(print(rd(a), call(1)), decl(a, lit({ n: 1 })), print(prop(call(1), 'n'), call(2), call(1)), asg(a, lit(5)), print(call(2)), call(1)), rd(a), seq(asg(a, lit(8)), comp(a, '+', lit(1)))],
	inner: { 1: 0, 2: 0 },
	setup: [print(call(0)), print(call(0))]
});

add('assign-zeros', ['decl.assignment-value', 'equality.strict', 'raw.no-proxy'], 'the value of an assignment is the value given to Set: assigning a zero of the other sign evaluates to that zero and leaves the variable', {
	raw: [y],
	setup: [decl(x, lit(0)), decl(y, NEG0), decl(z, lit(1))],
	effects: [seq(say('x'), print(X)), seq(say('y'), print(Y)), seq(say('z'), print(Z))],
	ops: [print(asg(x, NEG0), X), print(asg(y, lit(0)), Y), print(asg(z, NEG0), Z, asg(z, lit(0)), Z), print(asg(z, asg(x, NEG0)), Z, X), print(asg(x, NaN_), X, asg(x, NEG0), X)]
});
add('assign-values', ['decl.write', 'decl.assignment-value', 'equality.strict'], 'an assignment stores a state proxy for $state and the value for $state.raw; its value is what the variable holds', {
	raw: [y],
	setup: [decl(x, lit(0)), decl(y, lit(0)), decl(z, lit(0)), decl(u, lit(null))],
	effects: [seq(say('x'), print(prop(X, 'n'))), seq(say('y'), print(prop(Y, 'n')))],
	ops: [
		seq(asg(u, asg(x, lit({ n: 1 }))), print(same(U, X)), asg(u, lit(0)), print(prop(X, 'n'))),
		setProp(X, 'n', lit(2)),
		// the same object in both: the proxy of one is not the object of the other
		seq(asg(y, lit({ n: 5 })), print(same(asg(x, Y), Y), same(X, Y), prop(X, 'n'))),
		setProp(X, 'n', lit(6)),
		seq(setProp(Y, 'n', lit(7)), print(prop(Y, 'n'))),
		// a chain: the value of the inner assignment is the proxy, which the raw variable keeps
		seq(asg(y, asg(x, lit({ n: 8 }))), print(same(X, Y))),
		setProp(Y, 'n', lit(9))
	]
});

add('logical-assignment', ['decl.logical-assignment', 'decl.assignment-value'], '&&=, ||= and ??= evaluate the right operand only when ECMAScript does, and have the value of the logical expression', {
	fns: [seq(say('right'), lit(5))],
	setup: [decl(x, lit(1))],
	effects: [seq(say('run'), print(X))],
	ops: [1, 0, null, '', 's', { undef: true }, NEG0]
		.map((v) => (v !== null && typeof v === 'object' ? v : lit(v)))
		.map((v) => seq(...['&&', '||', '??'].map((op) => seq(asg(x, v), print(logic(x, op, call(0)), X)))))
});
add('logical-assignment-object', ['decl.logical-assignment', 'decl.write', 'decl.assignment-value'], 'a logical assignment that evaluates its right operand stores a state proxy of an object; one that does not leaves the variable and its readers', {
	raw: [y],
	setup: [decl(x, lit(null)), decl(y, lit(null))],
	effects: [seq(say('x'), print(X)), seq(say('y'), print(Y))],
	ops: [
		seq(print(same(logic(x, '??', lit({ n: 1 })), X)), logic(y, '||', lit({ n: 1 })), print(prop(X, 'n'))),
		seq(logic(x, '??', lit(1)), logic(x, '||', lit(2)), logic(y, '||', lit(3)), say('kept')),
		seq(logic(x, '&&', Y), print(same(X, Y))),
		logic(y, '&&', lit(0))
	]
});
add('logical-assignment-derived', ['decl.logical-assignment'], 'a logical assignment that short-circuits inside a derived still writes the variable: state_unsafe_mutation', {
	setup: [decl(x, lit(1)), decl(y, lit(0))],
	ops: [
		print(attempt(derived(logic(x, '||', lit(2))))),
		print(attempt(derived(logic(y, '&&', lit(2))))),
		print(attempt(derived(logic(y, '??', lit(2))))),
		print(attempt(derived(asg(x, lit(1))))),
		print(derived(bin('+', X, Y)), X, Y)
	]
});
add('logical-assignment-nan', ['decl.logical-assignment', 'equality.strict'], 'a logical assignment that short-circuits on NaN writes NaN again, which is a change: the reader runs', {
	setup: [decl(x, NaN_), decl(y, lit(3))],
	effects: [seq(say('x'), print(X)), seq(say('y'), print(Y))],
	ops: [logic(x, '&&', lit(1)), logic(x, '??', lit(1)), logic(y, '||', lit(1)), logic(x, '||', lit(1))]
});

add('compound', ['decl.compound', 'decl.assignment-value'], 'compound assignments and update expressions: values, conversions, and the runs of a reader', {
	setup: [decl(x, lit(5)), decl(y, lit('4')), decl(z, lit(null))],
	effects: [seq(say('x'), print(X)), seq(say('y'), print(Y, Z))],
	ops: [
		print(upd(x, '++', false), X, upd(x, '--', true), X, comp(x, '+', lit(3)), comp(x, '*', lit(2)), comp(x, '-', lit(1))),
		print(upd(y, '++', false), Y, comp(y, '+', lit('a')), upd(y, '--', false), Y),
		print(upd(z, '--', true), comp(z, '+', { undef: true }), comp(z, '+', lit(1))),
		seq(comp(x, '+', lit(0)), comp(x, '*', lit(1)), print(X)),
		seq(upd(x, '++', false), upd(x, '--', false), say('same value at the flush'))
	]
});
add('compound-order', ['decl.compound', 'decl.logical-assignment'], 'the current value is read before the right operand, which assigns the variable', {
	setup: [decl(x, lit(10)), decl(y, lit(1))],
	ops: [print(comp(x, '+', asg(x, lit(3))), X), print(comp(x, '-', upd(x, '++', false)), X), print(logic(y, '&&', bin('+', asg(y, lit(4)), Y)), Y)]
});
add('compound-equality', ['decl.compound', 'equality.strict'], 'the Set of a compound assignment or an update expression is a change unless the result is strictly equal to the current value: NaN after NaN is a change, -0 after 0 and the same number are not', {
	setup: [decl(x, NaN_), decl(y, lit(0)), decl(z, lit('4'))],
	effects: [seq(say('x'), print(X)), seq(say('y'), print(Y)), seq(say('z'), print(Z))],
	ops: [comp(x, '+', lit(1)), upd(x, '++', true), print(comp(y, '*', lit(-1)), Y), seq(comp(y, '+', lit(0)), comp(z, '+', lit(''))), comp(z, '*', lit(1)), comp(z, '-', lit(0))]
});

const nested = { obj: [['p', x], ['q', { arr: [y, z] }], ['r', u, lit({ n: 0 })]] };
add('pattern-declaration', ['decl.destructuring'], 'a declaration with a pattern: each name is a variable of its own with the state proxy of its value, and later changes of the object that was destructured are not seen', {
	raw: [g(4)],
	setup: [decl(g(4), lit({ p: { n: 1 }, q: [2, { n: 3 }] })), declPat(nested, rd(g(4)))],
	effects: [seq(say('x'), print(prop(X, 'n'))), seq(say('y'), print(Y)), seq(say('z'), print(prop(Z, 'n'))), seq(say('u'), print(prop(U, 'n')))],
	ops: [setProp(X, 'n', lit(10)), setProp(Z, 'n', lit(30)), asg(y, lit(20)), setProp(U, 'n', lit(40)), seq(setProp(rd(g(4)), 'p', lit(0)), setProp(prop(rd(g(4)), 'q'), 0, lit(0)), print(prop(X, 'n'), Y, prop(rd(g(4)), 'q', 0)))]
});
add('pattern-declaration-raw', ['decl.destructuring', 'raw.no-proxy'], 'a $state.raw declaration with a pattern: each name is a raw variable that holds its value itself', {
	raw: [x, y, z],
	setup: [decl(z, lit([{ n: 1 }, 2])), declPat({ arr: [x, y] }, Z)],
	effects: [seq(say('x'), print(prop(X, 'n'))), seq(say('y'), print(Y))],
	ops: [seq(print(same(X, prop(Z, 0))), setProp(X, 'n', lit(5)), print(prop(Z, 0, 'n'))), asg(y, lit(3)), asg(x, lit({ n: 7 }))]
});
add('pattern-assignment', ['decl.destructuring-assignment', 'decl.write'], 'a destructuring assignment stores a state proxy for $state and the value for $state.raw, does not modify the object, and evaluates to it', {
	raw: [y, u],
	setup: [decl(x, lit(0)), decl(y, lit(0)), decl(z, lit(0)), decl(u, lit({ p: { n: 1 }, q: [{ n: 2 }, 3] }))],
	effects: [seq(say('x'), print(prop(X, 'n'))), seq(say('y'), print(prop(Y, 'n'))), seq(say('z'), print(Z))],
	ops: [
		seq(print(same(asgPat({ obj: [['p', x], ['q', { arr: [y, z] }]] }, U), U)), print(same(X, prop(U, 'p')), same(Y, prop(U, 'q', 0)), prop(U, 'q', 1))),
		setProp(X, 'n', lit(10)),
		seq(setProp(Y, 'n', lit(20)), print(prop(U, 'q', 0, 'n'))),
		// the same values again: only the reader of the variable with a new proxy runs
		asgPat({ obj: [['p', x], ['q', { arr: [y, z] }]] }, U),
		asgPat({ obj: [['missing', z, lit(4)]] }, U)
	]
});
const overProxy = { obj: [['p', y], ['q', { arr: [z, u] }]] };
add('pattern-proxy-declaration', ['decl.destructuring'], 'a declaration that destructures a state proxy: each name is a variable of its own, which holds the state proxy of the property, and later changes of the destructured proxy are not seen', {
	setup: [decl(x, lit({ p: { n: 1 }, q: [2, { m: 3 }] })), declPat(overProxy, X), print(same(Y, prop(X, 'p')), same(U, prop(X, 'q', 1)))],
	effects: [seq(say('y'), print(prop(Y, 'n'))), seq(say('z'), print(Z)), seq(say('u'), print(prop(U, 'm')))],
	ops: [setProp(prop(X, 'p'), 'n', lit(4)), setProp(prop(X, 'q', 1), 'm', lit(5)), seq(setProp(prop(X, 'q'), 0, lit(6)), setProp(X, 'p', lit({ n: 0 }))), seq(asg(z, lit(7)), print(prop(X, 'q', 0)))]
});
add('pattern-proxy-assignment', ['decl.destructuring-assignment', 'decl.write'], 'a destructuring assignment from a state proxy, also in an effect, which then depends on the properties that the pattern reads', {
	raw: [u],
	setup: [decl(x, lit({ p: { n: 1 }, q: [2, { m: 3 }] })), decl(y, lit(0)), decl(z, lit(0)), decl(u, lit(0))],
	effects: [seq(say('assign'), asgPat(overProxy, X)), seq(say('y'), print(prop(Y, 'n'))), seq(say('z'), print(Z)), seq(say('u'), print(prop(U, 'm')))],
	ops: [print(same(Y, prop(X, 'p')), same(U, prop(X, 'q', 1)), Z), setProp(prop(X, 'q'), 0, lit(6)), setProp(Y, 'n', lit(4)), setProp(X, 'p', lit({ n: 9 })), print(same(asgPat(overProxy, X), X))]
});
add('pattern-swap', ['decl.destructuring-assignment'], 'a swap reads both variables before it assigns them; a variable that a pattern names twice has the last value', {
	setup: [decl(x, lit(1)), decl(y, lit(2))],
	effects: [seq(say('x'), print(X)), seq(say('y'), print(Y))],
	ops: [asgPat({ arr: [x, y] }, pair(Y, X)), asgPat({ arr: [x, x] }, pair(lit(7), lit(8))), asgPat({ arr: [x, y] }, pair(X, X))]
});

const heads = {
	raw: [y],
	setup: [decl(x, lit(0)), decl(y, lit(0)), decl(z, lit(0))],
	ops: [
		seq({ forOf: [x, lit([1, { n: 2 }, 3]), print(X)] }, print(X)),
		seq({ forIn: [y, lit({ p: 1, q: 2 }), comp(z, '+', Y)] }, print(Y, Z)),
		seq({ forOf: [x, lit([]), print(X)] }, print(X))
	]
};
add('for-heads', ['decl.for-head'], 'a state variable in the head of a for-of or for-in statement is assigned each value, in the order of ECMAScript, and keeps the last one', { ...heads, effects: [seq(say('x'), print(X)), seq(say('y'), print(Y))] });
add('for-heads-server', ['decl.for-head'], 'the same on the server, without effects', { ...heads, mode: 'server' });
add('for-heads-pattern-server', ['decl.for-head', 'decl.destructuring-assignment'], 'a pattern of state variables in the head: each iteration is a destructuring assignment', {
	raw: [y],
	mode: 'server',
	setup: [decl(x, lit(0)), decl(y, lit(0)), decl(z, lit(0))],
	ops: [seq({ forOf: [{ arr: [x, y] }, lit([[1, 2], [3, 4]]), print(X, Y)] }, print(X, Y)), seq({ forOf: [{ obj: [['p', z], ['q', x, lit(9)]] }, lit([{ p: 5 }, { p: 6, q: 7 }]), print(Z, X)] }, print(X, Y, Z))]
});

add('equality-variable', ['equality.strict', 'decl.write'], 'NaN after NaN is a change, -0 after +0 is not, for the initial value and for later ones, of $state and $state.raw; an effect that reads the variable through a derived value sees the same changes', {
	raw: [y],
	setup: [decl(x, NaN_), decl(y, NaN_), decl(z, lit(0)), decl(u, NEG0)],
	effects: [seq(say('x'), print(X)), seq(say('y'), print(Y)), seq(say('z'), print(Z)), seq(say('u'), print(U))],
	ops: [asg(x, NaN_), asg(x, NaN_), asg(y, NaN_), seq(asg(z, NEG0), asg(u, lit(0))), seq(asg(z, lit(1)), asg(u, lit('0'))), seq(asg(z, lit(1)), asg(u, lit(0)))]
});
add('equality-property', ['equality.strict'], 'the same for the properties of a state proxy, for an element and the length of an array, and for an object: a new proxy of the same object is a change, the current proxy is not', {
	raw: [z],
	setup: [decl(x, lit({ n: 0, m: 1, o: { k: 1 } })), decl(y, lit([0, 1])), decl(z, lit({ k: 1 }))],
	effects: [seq(say('n'), print(prop(X, 'n'))), seq(say('m'), print(prop(X, 'm'))), seq(say('o'), print(prop(X, 'o'))), seq(say('0'), print(prop(Y, 0))), seq(say('length'), print(prop(Y, 'length')))],
	ops: [
		seq(setProp(X, 'm', NaN_), setProp(X, 'n', NEG0), setProp(Y, 0, NEG0), setProp(Y, 'length', lit(2))),
		seq(setProp(X, 'm', NaN_), setProp(X, 'n', lit(0)), setProp(Y, 0, NaN_)),
		seq(setProp(Y, 0, NaN_), setProp(Y, 'length', lit(1))),
		setProp(X, 'o', prop(X, 'o')),
		setProp(X, 'o', Z),
		setProp(X, 'o', Z)
	]
});

add('raw-mutation', ['raw.mutation-not-reactive', 'raw.no-proxy', 'equality.strict'], 'mutating the value of a raw variable, also followed by list = list, runs no reader; a value that is not strictly equal does', {
	raw: [x, y],
	setup: [decl(x, lit([1])), decl(y, lit({ n: { m: 1 } }))],
	effects: [seq(say('x'), print(prop(X, 'length'))), seq(say('y'), print(prop(Y, 'n', 'm')))],
	ops: [
		print(push(X, lit(2)), prop(X, 'length')),
		seq(push(X, lit(3)), asg(x, X), print(prop(X, 2))),
		seq(setProp(X, 0, lit(9)), setProp(X, 'length', lit(1)), print(prop(X, 0), prop(X, 'length'))),
		seq(setProp(prop(Y, 'n'), 'm', lit(2)), setProp(Y, 'n', prop(Y, 'n')), asg(y, Y), print(prop(Y, 'n', 'm'))),
		seq(asg(x, lit([1])), asg(y, lit({ n: { m: 2 } })))
	]
});
const items = (/** @type {number} */ n) => print(prop(X, 'length'), ...Array.from({ length: n }, (_, i) => prop(X, i)));
const sets = (/** @type {any[]} */ ...vs) => vs.map((v, i) => setProp(X, i, lit(v)));
const len = (/** @type {number} */ n) => setProp(X, 'length', lit(n));
add('raw-mutation-methods', ['raw.mutation-not-reactive'], 'the mutating methods of arrays and delete on the value of a raw variable run no reader, also followed by an assignment of the same value', {
	raw: [x, y],
	setup: [decl(x, lit([3, 1, 2])), decl(y, lit({ n: 1, m: 2 }))],
	effects: [seq(say('x'), items(3)), seq(say('y'), print(prop(Y, 'n')))],
	ops: [
		seq(method('x.sort()', ...sets(1, 2, 3)), items(3)),
		seq(method('x.reverse()', ...sets(3, 2, 1)), items(3)),
		seq(method('x.shift()', ...sets(2, 1), del(X, 2), len(2)), items(3)),
		seq(method('x.unshift(8, 9)', setProp(X, 3, lit(1)), setProp(X, 2, lit(2)), ...sets(8, 9), len(4)), asg(x, X), items(4)),
		seq(method('x.splice(1, 2, 5)', setProp(X, 2, lit(1)), del(X, 3), setProp(X, 1, lit(5)), len(3)), items(3)),
		seq(method('x.copyWithin(0, 1)', ...sets(5, 1)), items(3)),
		seq(method('x.pop()', del(X, 2), len(2)), items(3)),
		seq(method('x.fill(0)', ...sets(0, 0)), asg(x, X), items(2)),
		seq(del(Y, 'n'), asg(y, Y), print(prop(Y, 'n'), prop(Y, 'm'))),
		seq(asg(x, lit([4])), asg(y, lit({ n: 3 })))
	]
});
add('raw-contains-proxy', ['raw.contains-proxy', 'raw.no-proxy'], 'a raw array with state proxies: reading an element gives the proxy, and its changes run the readers of the property only', {
	raw: [x],
	setup: [decl(y, lit({ n: 1 })), decl(z, lit([5])), decl(x, pair(Y, Z))],
	effects: [seq(say('n'), print(prop(X, 0, 'n'))), seq(say('element'), print(prop(X, 1, 0))), seq(say('variable'), print(prop(X, 'length')))],
	ops: [print(same(prop(X, 0), Y), same(prop(X, 1), Z)), setProp(prop(X, 0), 'n', lit(2)), seq(setProp(Y, 'n', lit(3)), print(prop(X, 0, 'n'))), push(prop(X, 1), lit(6)), setProp(prop(X, 1), 0, NaN_), setProp(prop(X, 1), 0, NaN_), setProp(X, 0, lit({ n: 0 }))]
});

add('const-property', ['decl.const', 'decl.initial-value'], 'the properties of the state proxy that a const variable holds can be changed, and run their readers', {
	keyword: 'const',
	setup: [decl(x, lit({ n: 1, l: [1] })), decl(y, lit(1))],
	effects: [seq(say('n'), print(prop(X, 'n'))), seq(say('l'), print(prop(X, 'l', 'length'))), seq(say('x'), print(X))],
	ops: [print(setProp(X, 'n', lit(2)), prop(X, 'n')), push(prop(X, 'l'), Y), setProp(X, 'l', lit([])), setProp(X, 'n', lit(2))]
});

// The compile error of state.decl.const is that of scoping (`SvelteStatic.Pkg03Scoping03`).
const CONST = [
	['assign', 'x = { n: 2 };'],
	['update', 'y++;'],
	['pattern', '({ n: x } = { n: 1 });'],
	['logical', 'y ||= 1;']
];

// ---- output ----------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
const HEAD = `// ${MARK} from the Lean model
// (formal/lean/SvelteReactivity/Pkg04State05*.lean, Annex D.1). Do not edit: regenerate.
import { defineTest } from '#harness';
`;
for (const c of cases) {
	const log = model(c.program);
	files.set(`${c.name}/main.svelte.js`, source(c.program, c.keyword));
	/** One line per operation: what was printed after its marker. @type {any[][]} */
	const steps = [];
	/** @type {any[]} */
	const before = [];
	for (const y of log) {
		if (y !== null && typeof y === 'object') steps.push([]);
		else (steps.at(-1) ?? before).push(y);
	}
	const lines = [before, ...steps].map((s) => '\t' + JSON.stringify(s)).join(',\n');
	files.set(
		`${c.name}/test.js`,
		`${HEAD}
/** What the program prints: during the setup, in the first flush, and in each handler with its flush. */
const expected = [
${lines}
];

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(c.description)},
	kind: 'runtime',
	modes: ['${c.mode}'],${log.includes('state_unsafe_mutation') ? `
	// a worker of its own: a legacy component loaded before in the same process changes the mode of
	// module code without a component context (sec-annex-f-unsafe-mutation)
	isolate: true,` : ''}
	test({ module: m, assert }) {
		const log = [];
		m.run(log);
		const observed = [[]];
		for (const x of log) {
			if (x !== null && typeof x === 'object') observed.push([]);
			else observed.at(-1).push(x);
		}
		assert.deepEqual(observed, expected);
	}
});
`
	);
}
for (const [name, statement] of CONST) {
	files.set(`const-${name}/main.svelte.js`, `// ${MARK}\nconst x = $state({ n: 1 });\nconst y = $state(1);\nexport function f() {\n\tx.n = y;\n\t${statement}\n}\n`);
	files.set(
		`const-${name}/test.js`,
		`${HEAD}
export default defineTest({
	spec: ["state.decl.const"],
	description: "a state variable declared with const cannot be assigned: ${statement.replace(/"/g, '\\"')}",
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
`
	);
}

let bad = 0;
const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)))
	: [];
for (const f of present) {
	if (files.has(f)) continue;
	if (check) {
		console.error(`extra file: ${f}`);
		bad++;
	} else fs.rmSync(path.join(OUT, f));
}
for (const [f, text] of files) {
	const file = path.join(OUT, f);
	const old = fs.existsSync(file) ? fs.readFileSync(file, 'utf8') : undefined;
	if (old === text) continue;
	if (check) {
		console.error(`${old === undefined ? 'missing' : 'different'} file: ${f}`);
		bad++;
	} else {
		fs.mkdirSync(path.dirname(file), { recursive: true });
		fs.writeFileSync(file, text);
	}
}
if (bad > 0) process.exit(1);
console.log(`${cases.length + CONST.length} tests ${check ? 'checked' : 'written'}`);
