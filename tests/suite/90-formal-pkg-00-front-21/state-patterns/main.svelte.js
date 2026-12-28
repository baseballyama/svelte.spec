import { log } from './log.js';
const given = { a: 1, in: { x: 1 }, more: 2, last: 3 };
let { a, in: inner, none = (log('default'), [0]), ...rest } = $state(given);
let [p, , q = 5, ...tail] = $state.raw([{ y: 1 }, 2, undefined, 3, 4]);
var late = $state(), early = typeof late;
$effect.root(() => { $effect(() => { log('effect', a, inner.x, none[0], rest.more, p.y, q, tail, late, early); }); });
export function change() { a++; inner.x = 'i'; none[0] = 'n'; rest.more = 'm'; q += 1; late = 'l'; log(given); }
export function raw() { p.y = 2; log(p.y); }
export function rawer() { p = { y: 3 }; tail = [...tail, 5]; }
