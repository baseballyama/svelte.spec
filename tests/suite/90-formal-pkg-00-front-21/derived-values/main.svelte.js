import { log } from './log.js';
let n = $state(1), o = $state({ a: 1, b: { c: 2 }, list: [1, 2, 3], e: 5 });
let double = $derived((log('double'), n * 2));
const big = $derived.by(() => { log('big'); for (let i = 0; ; i++) if (i > double) return i; });
const { a, b: { c = 'no', none = (log('default'), 'dflt') }, ['li' + 'st']: [first, , third = 0], ...rest } = $derived((log('object'), o));
const [x, ...ys] = $derived(o.list);
$effect.root(() => { $effect(() => { log('effect', double); }); });
export function show() { log(big, big, double); log(a, c, none, first, third, rest, x, ys); }
export function set(v) { n = v; log(double); }
export function override(v) { log(double = v, double++, double, double ??= 1); }
export function change() { o.a = 10; o.b.c = undefined; o.list.push(4); o.f = 6; }
