#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-21) for the semantics of Svelte modules
 * (conformance.compiler.module) from the Lean model: the command `svelte-model pkg-00-front-21`
 * (formal/lean/SvelteRender/Pkg00Front21Command.lean), which checks the modules, compiles them with the function that the
 * theorems are about, and runs the output.
 *
 * Each case is a program of modules. The files of the test are exactly the texts that the model compiles. After the
 * start and after each operation (a call of a function that the entry exports, or `flushSync()`), the output is
 * compared, and at the end the names of the exports. An uncaught error is a line `throws Name!`.
 *
 * The script stops if the model rejects a module, if its engine does not know an operation, or if the run of the
 * source by the rules of the specification differs from that of the output, which the theorem excludes.
 *
 *   node tools/lean-packages/00-front-21.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { BIN } from '../lean-syntax/front.js';
import { optValue } from '../lean-check/codes.js';
import { moduleTree } from './lib/00-front-21-trees.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-00-front-21';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

const LOG = `/** The text of a value: the entries of arrays and plain objects are written out. */
const text = (v) => {
	if (typeof v === 'function') return '[function]';
	if (v instanceof Promise) return '[promise]';
	if (v instanceof Error) return v.name + '!';
	if (Array.isArray(v)) return '[' + Array.from({ length: v.length }, (_, i) => text(v[i])).join(', ') + ']';
	if (typeof v === 'object' && v !== null) return '{' + Object.keys(v).map((k) => k + ': ' + text(v[k])).join(', ') + '}';
	return String(v);
};

/** The output of a module. */
export const log = (...values) => console.log(values.map(text).join(' '));

/** \`act()\` as a test performs it: an error that is not caught is a line of the output. */
export async function perform(act) {
	try {
		await act();
	} catch (e) {
		log('throws', e);
	}
	await new Promise((f) => setTimeout(f));
}
`;

/** @type {Array<{ name: string, description: string, files: Record<string, string>, ops: string[], co?: any, server?: boolean }>} */
const cases = [];
/** @param {string} name @param {string} description @param {string | Record<string, string>} code @param {string[]} [ops] @param {{ co?: any, server?: boolean }} [more] */
const run = (name, description, code, ops = [], more = {}) =>
	cases.push({
		name,
		description,
		ops,
		files: Object.fromEntries(Object.entries(typeof code === 'string' ? { 'main.svelte.js': code } : code).map(([f, t]) => [f, `import { log } from './log.js';\n${t.trim()}\n`])),
		...more
	});

run(
	'assignments',
	'Every form of assignment to a state variable, a raw state and a member: the operands are evaluated once and in order, the value of the assignment is the value that is assigned, and a logical assignment evaluates its right side only if it assigns',
	`
let n = $state(1), raw = $state.raw({ a: 1 }), o = $state({ a: 1, list: [1] }), none = $state();
const say = (x) => { log('eval', x); return x; };
$effect.root(() => { $effect(() => { log('effect', n, raw, o.a, o.list, none); }); });
export function plain() { log(n = say(2), n); log(raw = { a: 2 }, raw.a); const given = { b: 1 }; log((none = given) === given, none === given, none.b); }
export function compound() { log(n += say(3), n -= 1, n *= 4, n /= 2, n %= 5, n **= 2, n <<= 2, n |= 1, n & 3, n ^ 2, n >> 1); }
export function update() { log(n++, ++n, n--, --n, n); o['a']++; log(o.a, -n, +'3', ~n, !n, void n, typeof n); }
export function logical() { none = undefined; log(none ??= say('x'), none ??= say('y'), none &&= say(0), none &&= say(1), none ||= say('z'), none); }
export function member() { let i = 0; const at = () => { i += 1; return 'a'; }; o[at()] += 10; log(o.a, i); o[at()] ??= say('no'); o[at()] &&= say('yes'); log(o.a, i); }
export function pattern() { [n, o.a = say('d'), ...o.list] = [7, undefined, 8, 9]; ({ a: raw, ['b' + 1]: none = n, ...o.rest } = { a: { a: 'r' }, c: 1, d: 2 }); log(n, o, raw, none); }
export function swap() { [n, none] = [none, n]; log(n, none); }`,
	['plain()', 'compound()', 'update()', 'logical()', 'member()', 'pattern()', 'swap()']
);

run(
	'derived-values',
	'Deriveds are computed when they are read and only if something that they read has changed; an assignment overrides the value until then; patterns make one derived for each name',
	`
let n = $state(1), o = $state({ a: 1, b: { c: 2 }, list: [1, 2, 3], e: 5 });
let double = $derived((log('double'), n * 2));
const big = $derived.by(() => { log('big'); for (let i = 0; ; i++) if (i > double) return i; });
const { a, b: { c = 'no', none = (log('default'), 'dflt') }, ['li' + 'st']: [first, , third = 0], ...rest } = $derived((log('object'), o));
const [x, ...ys] = $derived(o.list);
$effect.root(() => { $effect(() => { log('effect', double); }); });
export function show() { log(big, big, double); log(a, c, none, first, third, rest, x, ys); }
export function set(v) { n = v; log(double); }
export function override(v) { log(double = v, double++, double, double ??= 1); }
export function change() { o.a = 10; o.b.c = undefined; o.list.push(4); o.f = 6; }`,
	['show()', 'show()', 'set(5)', 'override(100)', 'show()', 'set(6)', 'change()', 'show()']
);

run(
	'state-patterns',
	'A state declaration with a pattern makes one state for each name, with proxied values for $state and without for $state.raw; a default value is evaluated only for undefined',
	`
const given = { a: 1, in: { x: 1 }, more: 2, last: 3 };
let { a, in: inner, none = (log('default'), [0]), ...rest } = $state(given);
let [p, , q = 5, ...tail] = $state.raw([{ y: 1 }, 2, undefined, 3, 4]);
var late = $state(), early = typeof late;
$effect.root(() => { $effect(() => { log('effect', a, inner.x, none[0], rest.more, p.y, q, tail, late, early); }); });
export function change() { a++; inner.x = 'i'; none[0] = 'n'; rest.more = 'm'; q += 1; late = 'l'; log(given); }
export function raw() { p.y = 2; log(p.y); }
export function rawer() { p = { y: 3 }; tail = [...tail, 5]; }`,
	['change()', 'raw()', 'rawer()']
);

run(
	'state-fields',
	'State fields of classes: public and private, raw and derived, declared in the class body or in the constructor, with inheritance, private methods and brand checks; the fields are accessors of the prototype',
	`
class Base {
	n = $state(1);
	#secret = $state({ v: 0 });
	raw = $state.raw([1]);
	double = $derived(this.n * 2);
	#sum = $derived.by(() => this.double + this.#secret.v);
	'a key' = $state('k');
	static count = 0;
	static { this.count += 1; }
	plain = this.n + 1;
	late;
	#own;
	constructor(start) {
		this.late = $state(start);
		this.#own = $state.raw(start);
		this.half = $derived(this.late / 2);
		Base.count++;
	}
	get sum() { return this.#sum; }
	set sum(v) { this.#sum = v; }
	bump() { this.#secret.v++; this.#own += 1; this.late++; return this.#add(1) + this.#own; }
	#add(k) { return this.n += k; }
	static is(o) { return #secret in o; }
}
class Sub extends Base {
	extra = $state(this.n + 10);
	constructor() { super(4); this.n = 7; }
	get sum() { return 'sub ' + super.sum; }
	set sum(v) { super.sum = v; }
	bump() { return [super.bump(), this.extra]; }
}
const b = new Base(2), s = new Sub();
$effect.root(() => { $effect(() => { log('effect', b.n, b.sum, b.late, b.half, b['a key']); }); });
log(Object.keys(b), Object.keys(s), Base.count, 'n' in b, Base.is(b), Base.is({}), b.plain, s instanceof Base, Sub.name);
export function bump() { log(b.bump(), s.bump()); }
export function show() { log(b.sum, s.sum, b.half, b.raw, s.half, s.double); }
export function set() { b.n = 100; b['a key'] = 'z'; b.sum = 'over'; log(b.sum); s.sum = 'x'; log(s.sum); }`,
	['show()', 'bump()', 'show()', 'set()', 'bump()']
);

run(
	'classes',
	'Classes without runes: fields, accessors, computed and static members, super in methods and object literals, new.target, constructors that return an object, and the order of evaluation',
	`
const at = (x) => { log('key', x); return x; };
class A {
	[at('one')] = (log('init one'), 1);
	static [at('two')] = this.name;
	[at('three')]() { return this.one; }
	#p = 1;
	static #q = 5;
	get p() { return this.#p; }
	set p(v) { this.#p = v * 2; }
	static q() { return A.#q; }
	constructor(...args) { log('A', args, new.target.name); }
	who() { return 'A' + this.tag(); }
	tag() { return '!'; }
}
const B = class extends A { tag() { return '?'; } who() { return [super.who(), super.tag()]; } arrow = () => super.who(); };
class C extends A { constructor() { const f = () => super('c'); f(); return { own: this.one }; } }
const a = new A(1, 2), b = new B(3);
a.p = 4; a.p += 1;
log(a.three(), A.two, a.p, A.q(), b.who(), b.arrow(), B.name, new C(), typeof A, a.constructor === A);
const base = { hi() { return 'hi ' + this.n; } };
const o = { __proto__: base, n: 1, hi() { return super.hi() + '!'; }, get twice() { return this.n * 2; }, set twice(v) { this.n = v; }, ['x' + 1]: 2, ...{ y: 3 } };
o.twice = 5;
log(o.hi(), o.twice, o);
function Old(x) { this.x = x; }
Old.prototype.get = function () { return this.x; };
log(new Old(3).get(), new Old(3) instanceof Old);
export function errors() { try { a.none(); } catch (e) { log(e, e instanceof TypeError); } try { A(); } catch (e) { log(e); } class D extends A { constructor() { log(typeof this); } } new D(); }`,
	['errors()']
);

run(
	'control-flow',
	'Loops with labels, break and continue, switch with fall through, try with finally, and block scopes, with state in the heads and the bodies',
	`
let n = $state(0), seen = $state([]);
const add = (x) => { seen.push(x); };
export function loops() {
	outer: for (let i = 0; i < 4; i++) { for (let j = 0; ; j++) { if (j > i) continue outer; if (i === 3) break outer; add(i * 10 + j); } }
	while (n < 3) { n++; if (n === 2) continue; add('w' + n); }
	do { n--; add('d' + n); } while (n > 1);
	for (const k in { a: 1, b: 2 }) add(k);
	for (const [k, v = 'v'] of [['x', 1], ['y']]) add(k + v);
	block: { add('in'); if (n) break block; add('out'); }
	log(seen, n);
}
export function closures() { const fs = []; for (let i = 0; i < 3; i++) { fs.push(() => i++); fs[i](); i--; i++; } log(fs.map((f) => f())); var v = 1; { let v = 2; add(v); } log(v); }
export function choose(x) { switch (x) { case 1: add('one'); case n: add('n'); break; default: add('default'); case 'z': add('z'); } log(seen.slice(-2)); }
export function tries() {
	const f = (x) => { try { if (x) throw new Error('x'); return 'try'; } catch ({ message }) { return 'catch ' + message; } finally { add('finally'); if (x === 2) return 'finally'; } };
	log(f(0), f(1), f(2));
	for (const i of [1, 2]) { try { continue; } finally { log('after', i); } }
	throw new TypeError('out');
}`,
	['loops()', 'closures()', 'choose(1)', 'choose(6)', "choose('q')", 'tries()']
);

run(
	'functions',
	'Functions: hoisting, default and rest parameters, arguments, this, closures over state, call by spread, optional chains, templates, tags, and the comma, conditional and in operators',
	`
let o = $state({ f(x) { return [this === o, x]; }, deep: { g: () => n } }), n = $state(1), nothing = $state(null);
log(hoisted(2), typeof later);
function hoisted(a, b = a + 1, ...rest) { return [a, b, rest, arguments.length]; }
var later = function fact(k) { return k < 2 ? 1 : k * fact(k - 1); };
const tag = (parts, ...xs) => parts.raw.join('|') + xs.join('&');
export function calls() {
	log(hoisted(...[1, 2], 3, ...'ab'), later(5), hoisted.length, hoisted.name, (() => {}).name);
	log(o.f(1), o?.f?.(2), nothing?.x.y.z, nothing?.[log('never')], o.none?.(log('never')), o.deep?.g());
	log(\`a\${n}b\${o.deep.g() + 1}\`, tag\`x\${1}\\n\${2}z\`);
	log((1, 2), n ? 'yes' : 'no', 'deep' in o, delete o.f, 'f' in o, nothing ?? 'null', n && 'and', 0 || 'or');
}
export function dead() { try { early; } catch (e) { log(e); } let early = 1; return missing; }
export const curry = (a) => (b) => { n = a + b; log(n); };
export function late() { curry(1)(2); const again = curry('s'); again(n); }`,
	['calls()', 'dead()', 'late()']
);

run(
	'iterators',
	'Generators and iterators: values, return, delegation, early exit, the closing of an iterator by patterns and loops, and spread',
	`
let total = $state(0);
function* count(to) { try { for (let i = 0; i < to; i++) { const got = yield i; if (got) total += got; } return 'end'; } finally { log('closed', to); } }
function* all() { log('result', yield* count(2)); yield* ['x', 'y']; }
const own = { *[Symbol.iterator]() { yield 1; yield 2; } };
$effect.root(() => { $effect(() => { log('total', total); }); });
export function manual() { const g = count(3); log(g.next(), g.next(10), g.next(5), g.next(1), g.next()); }
export function use() { log([...all()], Array.from(own), Math.max(...own)); }
export function exit() { for (const x of count(5)) { if (x === 1) break; } const [a] = count(7); const [, , , d = 'd'] = own; log(a, d); let [p, ...q] = all(); log(p, q); }
export function returned() { const g = count(2); g.next(); log(g.return('r'), g.next()); for (const x of 5) log(x); }`,
	['manual()', 'use()', 'exit()', 'returned()']
);

run(
	'async-functions',
	'Async functions, await in control flow, for await, rejections and top-level await; an assignment after an await runs the effects',
	`
let n = $state(0);
const wait = (x) => new Promise((f) => f(x));
$effect.root(() => { $effect(() => { log('effect', n); }); });
const top = await wait('top');
log(top);
export async function add(k) { log('start'); n += await wait(k); log('after', n); return n; }
export async function order() { const p = add(1); log('sync', p); log(await p); for (const x of [1, 2]) n += await wait(x); for await (const y of [wait('a'), 'b']) log(y); }
export async function fails() { try { await Promise.reject(new Error('no')); } catch (e) { log(e); } finally { log(await 'finally'); } throw new TypeError('late'); }
export async function chain() { log(await wait(1).then((x) => x + 1).then((x) => { throw new Error(x); }).then(null, (e) => e.message)); }`,
	['add(2)', 'order()', 'fails()', 'chain()']
);

run(
	'effects',
	'Effects: $effect.pre before $effect, teardown functions, nested effects, $effect.root and its cleanup, $effect.tracking and untrack; an effect outside a root throws',
	`
import { untrack, flushSync } from 'svelte';
let n = $state(0), m = $state(0), on = $state(true);
log($effect.tracking());
const stop = $effect.root(() => {
	$effect(() => { log('effect', n, $effect.tracking(), untrack(() => m)); return () => { log('teardown', n); }; });
	$effect.pre(() => { log('pre', n); });
	$effect(() => { if (on) { $effect(() => { log('nested', m); return () => log('nested teardown'); }); } });
	return () => log('root teardown');
});
export function add() { n += 1; n += 1; log('added'); }
export function inner() { m++; }
export function off() { on = false; flushSync(); log('flushed'); }
export function end() { stop(); n = 100; }
export function orphan() { $effect(() => {}); }`,
	['add()', 'inner()', 'off()', 'inner()', 'end()', 'orphan()']
);

run(
	'proxies',
	'State proxies: nested objects and arrays, new and deleted properties, key enumeration, identity, array methods, class instances, and $state.snapshot, $state.eager and $effect.pending',
	`
class Box { v = 1; }
const box = new Box(), given = { x: 1 };
let o = $state({ a: { b: [1, { c: 2 }] }, box }), list = $state([3, 1]);
$effect.root(() => {
	$effect(() => { log('keys', Object.keys(o), 'z' in o); });
	$effect(() => { log('list', list.length, list.map((x) => x * 2), list.includes(5)); });
	$effect(() => { log('deep', o.a?.b[1].c); });
});
export function deep() { o.a.b[1].c++; o.a.b.push({ c: 9 }); o.box.v = 2; log(o.box === box, o.a.b[2].c); }
export function keys() { o.z = 1; delete o.a; }
export function array() { list.push(5); list[4] = 6; list.length = 4; log(list.pop(), list.join(), list.filter((x) => x).concat([0])); }
export function same() { o.g = given; o.g.x = 2; log(o.g === given, given.x, o.g === o.g); list[0] = list[0]; }
export function snap() { const s = $state.snapshot(o); s.g.x = 3; log(s, o.g.x, $state.eager(list.length)); $effect.root(() => { log($effect.pending()); }); const { z, ...rest } = o; log(z, rest); }`,
	['deep()', 'keys()', 'array()', 'same()', 'snap()']
);

run(
	'module-graph',
	'Modules: default exports of each form, renamed, namespace and star exports, cycles, live bindings of states and functions, a JSON module with its import attribute, and a dynamic import',
	{
		'main.svelte.js': `
import make, { state, bump as up, self as me } from './a.svelte.js';
import * as a from './a.svelte.js';
import Klass, { 'odd name' as odd } from './b.svelte.js';
export * from './b.svelte.js';
export * as ns from './a.svelte.js';
import json from 'data:application/json,{"j":[1]}' with { type: 'json' };
export { default as Same, value as other } from './b.svelte.js';
export default (log('default'), class { m() { return 'm'; } });
log('main', make(), state, a.plain, odd, new Klass().k, me === a.self, Klass.name, json);
$effect.root(() => { $effect(() => { log('effect', state.n, a.state.n); }); });
export function bump() { up(); log(a.plain, state.n, Object.keys(a)); }
export async function load() { const m = await import('./late.svelte.js'); log(m.default, m.x, (await import('./late.svelte.js')).x); }`,
		'a.svelte.js': `
import { value } from './b.svelte.js';
export const state = $state({ n: 1 });
export let plain = 'p';
export default function () { return 'made ' + value + state.n; }
export function bump() { state.n++; plain += '+'; }
export { bump as self };
log('a');`,
		'b.svelte.js': `
import { state } from './a.svelte.js';
export default class Klass { k = $state(1); }
export const value = 'v';
const x = 'odd';
export { x as 'odd name' };
try { log(state); } catch (e) { log('b', e); }`,
		'late.svelte.js': `
import { state } from './a.svelte.js';
log('late', state.n);
export let x = 1;
x += 1;
export default x + 40;`
	},
	['bump()', 'load()', 'bump()']
);

run(
	'typescript',
	'A .svelte.ts module behaves as the module without its types: annotations, wrappers around assignment targets and runes, generics, overloads and declarations have no effect',
	{
		'main.svelte.ts': `
import { type Point, move } from './point.svelte.js';
import type { Never } from './never.js';
interface Local<T> { v: T }
type Either = Local<number> | null;
let n = $state<number>(1), either: Either = $state.raw({ v: 1 } as Local<number>);
const twice: number = $derived((n as number) * 2)!;
let { v, ...rest } = $derived(either as Local<number>);
abstract class Base<T> { protected abstract k: T; declare readonly d: Never; private readonly x: number = $state(5); get y(): number { return this.x; } }
class Impl extends Base<string> implements Local<string> { k = 'k'; v!: string; w?: number = $derived(this.y + 1); constructor(public$?: number) { super(); } }
$effect.root((): void => { $effect((): (() => void) => { log('effect', twice satisfies number, v); return () => {}; }); });
export function over(a: string): string;
export function over(this: unknown, a: any, b?: Point): any { (n as any) += 1; either!.v++; either = { v: n }; log(a, b, twice, v, rest); return a; }
export const cls = <T,>(x: T): void => { const i = new Impl(); log(i.k, i.v, i.w, move({ x: 1, y: 2 }), x as unknown as Never); };`,
		'point.svelte.js': `export const move = (p) => ({ ...p, x: p.x + 1 });`
	},
	["over('a')", 'cls(1)', "over('b')"]
);

run(
	'typescript-syntax',
	'The removal of the types keeps every operator, key, label, elision and function kind: types in heads, patterns, catch clauses, templates, generic calls and classes',
	{
		'main.svelte.ts': `
import { type Shape, area as size, type Shape as Other } from './shape.svelte.js';
export type { Shape } from './shape.svelte.js';
type Row = [string, number?];
let n: number = $state(3), list = $state<Array<number | null>>([1, , 2] as any), last!: string;
const tag = <T,>(parts: TemplateStringsArray, ...xs: T[]): string => parts.raw.join('|') + xs.join('&');
function* pairs(this: void, to: number = 2): Generator<Row> { outer: for (let i = 0 as number; ; i++) { for (const k of ['a', 'b'] as const) { if (i > to) break outer; if (i % 2) continue outer; yield [k, i]; } } }
abstract class Shape2<T extends object = {}> { [key: string]: any; static #made: number = 0; abstract side(): number; protected abstract readonly unit: string; #w = $state<number>(2); get w(): number { return this.#w!; } set w(v: number) { this.#w = v; } static make<U>(this: new () => U): U { Shape2.#made++; return new this(); } static get made(): number { return Shape2.#made; } }
class Square extends Shape2<{ x: 1 }> { declare foo: string; override side(): number { return this.w ** 2; } get unit() { return 'cm'; } }
export function operators(): void { n -= 1; (n as number) *= 4; n! --; ++(n as any); log(n, (n as number) - 2, -n!, n > 7 && !(n < 8), (n % 3) as unknown, typeof (n as any), n ?? 0, (n as any) | 1); [n, list[1]!] = [1 as number, 5]; log(n, list, 1 in list); last = 'l'; log(last!, last?.length!); }
export function heads(): void { let x: number; for (x of [7, 8] as number[]) n += x; for (const { a, b = 2 } of [{ a: 1 }] as { a: number; b?: number }[]) log(a, b); for (const [k, v] of pairs(2)) log(k, v); try { throw new Error('e'); } catch ({ message }: any) { log(message); } finally { log(n); } if (n) { interface Local {} } else log('no'); switch (n as number) { case 16 as number: log('case'); break; default: log('default'); } }
export function classes(): void { const s = Square.make(); s.w += 1; log(s.side(), s.unit, 'foo' in s, Square.made, size(s as Other), tag<number>\`a\${n as number}\\n\${2!}b\`); }
export const later = async <T,>(x?: T, ...rest: T[]): Promise<number> => { const y = await (x as any); log(y, rest, later.length); return rest.length satisfies number; };`,
		'shape.svelte.js': `export const area = (s) => s.w * s.w - 1;`
	},
	['operators()', 'heads()', 'classes()', "later('x', 1, 2)"]
);

run(
	'development',
	'In development mode $inspect(...).with(f) calls f at once and after every change; $inspect.trace, the checks of equality operators, of console calls and of used assignments give their warnings and do not change the behavior, and neither does what is done around an await',
	`
const given = { list: [1] }, wait = (x) => new Promise((f) => f(x));
let o = $state(given), n = $state(1);
const same = (a, b) => [a === b, a !== b, a == b, a != b];
$effect.root(() => { $inspect(n, o.list.length).with((type, a, b) => { log(type, a, b); }); });
export function change() { n++; o.list.push(2); }
export function trace() { $inspect.trace((log('label'), 'x')); return n; }
export function used() { log((o.x = 1) + (o.y ??= 2), same(o, o), same(1, '1')); let k; k = o.z = { a: 1 }; log(k.a, o.z.a); }
export function checks() { console.debug(1, o); console?.info?.(o.list); console['debug'](o); console.debug(n, given); log(o === given, o != given, o === o, o == n, n !== 1); }
export async function waits() { n += await wait(1); for await (const x of [wait('a'), 'b']) log(x); log(n, await (async () => await wait('in'))()); }`,
	['change()', 'used()', 'checks()', 'waits()'],
	{ co: { dev: true } }
);
run(
	'production',
	'In production mode the arguments of $inspect, the callback and the label of $inspect.trace are not evaluated, and no equality operator, console call or used assignment gives a warning',
	`
let n = $state(1);
$inspect(log('no'), n);
$inspect(log('no')).with((log('no'), () => {}));
export function f() { $inspect.trace(log('no')); n++; return log('f', n); }
const given = {};
let o = $state(given);
export async function g() { let k; k = o.z = { a: 1 }; log(k === o.z, o === given, k.a); console.debug(o); log(await k.a); }`,
	['f()', 'g()']
);
run(
	'development-server',
	'In development mode on the server $inspect(...).with(f) evaluates f, then the values, and calls f once with "init"; the label of $inspect.trace is not evaluated, and there are no checks',
	`
const given = { a: 1 };
let o = $state(given), n = $state(1);
const say = (x) => { log('eval', x); return x; };
$inspect(say(n), o).with((say('callback'), (type, ...values) => { log(type, values, values[1] === given); }));
n++;
export const traced = (() => { $inspect.trace(say('label')); return n; })();
log(traced, o === given, (o.x = { b: 1 }) === o.x, await o.x.b, $derived.name);`.replace(', $derived.name', ''),
	[],
	{ co: { dev: true }, server: true }
);

run(
	'async-derived',
	'With experimental.async, a declarator with an await in the argument of $derived cannot be evaluated by a function of a module: it is no step of an instance script, and its expression is not evaluated',
	`
let n = $state(2);
export async function f() { const d = $derived((log('compute'), await n)); log(d); }
export const root = () => { $effect.root(() => { f().catch((e) => log('caught', e)); }); };`,
	['f()', 'root()'],
	{ co: { experimental: { async: true } } }
);
run(
	'async-derived-server',
	'With experimental.async, on the server a declarator with an await in the argument of $derived waits for the value and declares a derived, also with a pattern',
	`
let n = $state(2);
const wait = (x) => new Promise((f) => f(x));
const d = $derived((log('compute', n), await wait(n * 2)));
const { a, b = 3 } = $derived(await wait({ a: 1 }));
log(d, a, b);`,
	[],
	{ co: { experimental: { async: true } }, server: true }
);

run(
	'server',
	'On the server a state is an ordinary variable without a proxy, deriveds are computed when they are read, effects do not run and their arguments are not evaluated, $effect.root returns a function, and $effect.tracking() is false',
	`
const given = { n: 1 };
let o = $state(given), raw = $state.raw([1]), { a, ...rest } = $state({ a: 1, b: 2 });
let double = $derived((log('double'), o.n * 2));
class Box { v = $state(1); #w = $state.raw(2); twice = $derived(this.v * 2); constructor() { this.late = $state(5); } get w() { return this.#w++; } }
const box = new Box();
$effect.root((log('no'), () => { log('no'); }))();
log(o === given, double, a++, a, rest, $effect.tracking(), $state.snapshot(o) === o, $state.eager(raw));
o = { n: 5 };
box.v += 1;
log(double, given.n, box.v, box.twice, box.w, box.w, box.late);`,
	[],
	{ server: true }
);

// ---- the model ------------------------------------------------------------------------------------

/** @type {string[]} */
const failures = [];
/** @type {Map<string, string>} */
const files = new Map();

const inputs = [];
for (const c of cases) {
	const modules = [];
	for (const [f, text] of Object.entries(c.files)) modules.push(await moduleTree(`./${f.replace(/\.ts$/, '.js')}`, f, text));
	const co = { filename: '/main.svelte.js', generate: c.server ? 'server' : 'client', dev: false, ...c.co };
	const ops = c.ops.map((o) => {
		if (o === 'flushSync()') return 'flush';
		const [, name, args] = /** @type {RegExpExecArray} */ (/^(\w+)\((.*)\)$/s.exec(o));
		const lit = (/** @type {any} */ v) => (typeof v === 'string' ? { string: { value: v } } : typeof v === 'number' ? { number: { text: String(v) } } : { boolean: { value: v } });
		return { call: { name, args: JSON.parse(`[${args.replaceAll("'", '"')}]`).map(lit) } };
	});
	inputs.push({ modules, compileOptions: optValue(co, '/main.svelte.js'), ops });
}
const outputs = JSON.parse(execFileSync(BIN, ['pkg-00-front-21'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

for (const [k, c] of cases.entries()) {
	const o = outputs[k];
	if (!o.steps || !o.same) {
		failures.push(`${c.name}: ${JSON.stringify(o).slice(0, 1500)}`);
		continue;
	}
	for (const [f, text] of Object.entries(c.files)) files.set(`${c.name}/${f}`, text);
	files.set(`${c.name}/log.js`, LOG);
	const [start, ...rest] = o.steps;
	const lines = (/** @type {string[]} */ l) => JSON.stringify(l);
	// with the warning `console_log_state`, the runtime can write to the console, too; `log` writes strings
	const own = c.co?.dev && !c.server ? "logs.filter((line) => typeof line === 'string')" : 'logs';
	const body = `
		assert.deepEqual(${own}, ${lines(start)});
		assert.deepEqual(Object.keys(module).sort(), ${lines(o.keys)});${
			c.ops.length
				? `
		for (const [name, act, expected] of [
${c.ops.map((s, i) => `\t\t\t[${JSON.stringify(s)}, () => module.${s}, ${lines(rest[i])}]`).join(',\n')}
		]) {
			logs.length = 0;
			await perform(act);
			assert.deepEqual(${own}, expected, name);
		}`
				: ''
		}`;
	const head = `// Generated by tools/lean-packages/00-front-21.js from the Lean model
// (formal/lean/SvelteRender/Pkg00Front21*.lean, \`pkg-00-front-21\`). Do not edit: regenerate.
import { defineTest } from '#harness';
${c.ops.length ? "import { perform } from './log.js';\n" : ''}`;
	files.set(
		`${c.name}/test.js`,
		`${head}
export default defineTest({
	spec: ['conformance.compiler.module'],
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['${c.server ? 'server' : 'client'}'],
${o.warnings.length ? `\truntimeWarnings: ${JSON.stringify(o.warnings)},\n` : ''}${c.co ? `\tcompileOptions: ${JSON.stringify(c.co)},\n` : ''}	async ${c.server ? 'testServer' : 'test'}({ assert, module, logs }) {${body}
	}
});
`
	);
}

if (failures.length) {
	console.error(failures.join('\n'));
	process.exit(1);
}
if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${NAME}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: cases.length }));
}
