import { log } from './log.js';
let n = $state(1), raw = $state.raw({ a: 1 }), o = $state({ a: 1, list: [1] }), none = $state();
const say = (x) => { log('eval', x); return x; };
$effect.root(() => { $effect(() => { log('effect', n, raw, o.a, o.list, none); }); });
export function plain() { log(n = say(2), n); log(raw = { a: 2 }, raw.a); const given = { b: 1 }; log((none = given) === given, none === given, none.b); }
export function compound() { log(n += say(3), n -= 1, n *= 4, n /= 2, n %= 5, n **= 2, n <<= 2, n |= 1, n & 3, n ^ 2, n >> 1); }
export function update() { log(n++, ++n, n--, --n, n); o['a']++; log(o.a, -n, +'3', ~n, !n, void n, typeof n); }
export function logical() { none = undefined; log(none ??= say('x'), none ??= say('y'), none &&= say(0), none &&= say(1), none ||= say('z'), none); }
export function member() { let i = 0; const at = () => { i += 1; return 'a'; }; o[at()] += 10; log(o.a, i); o[at()] ??= say('no'); o[at()] &&= say('yes'); log(o.a, i); }
export function pattern() { [n, o.a = say('d'), ...o.list] = [7, undefined, 8, 9]; ({ a: raw, ['b' + 1]: none = n, ...o.rest } = { a: { a: 'r' }, c: 1, d: 2 }); log(n, o, raw, none); }
export function swap() { [n, none] = [none, n]; log(n, none); }
