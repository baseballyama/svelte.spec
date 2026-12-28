import { log } from './log.js';
let o = $state({ f(x) { return [this === o, x]; }, deep: { g: () => n } }), n = $state(1), nothing = $state(null);
log(hoisted(2), typeof later);
function hoisted(a, b = a + 1, ...rest) { return [a, b, rest, arguments.length]; }
var later = function fact(k) { return k < 2 ? 1 : k * fact(k - 1); };
const tag = (parts, ...xs) => parts.raw.join('|') + xs.join('&');
export function calls() {
	log(hoisted(...[1, 2], 3, ...'ab'), later(5), hoisted.length, hoisted.name, (() => {}).name);
	log(o.f(1), o?.f?.(2), nothing?.x.y.z, nothing?.[log('never')], o.none?.(log('never')), o.deep?.g());
	log(`a${n}b${o.deep.g() + 1}`, tag`x${1}\n${2}z`);
	log((1, 2), n ? 'yes' : 'no', 'deep' in o, delete o.f, 'f' in o, nothing ?? 'null', n && 'and', 0 || 'or');
}
export function dead() { try { early; } catch (e) { log(e); } let early = 1; return missing; }
export const curry = (a) => (b) => { n = a + b; log(n); };
export function late() { curry(1)(2); const again = curry('s'); again(n); }
