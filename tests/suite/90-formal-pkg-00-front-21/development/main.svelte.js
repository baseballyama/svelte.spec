import { log } from './log.js';
const given = { list: [1] }, wait = (x) => new Promise((f) => f(x));
let o = $state(given), n = $state(1);
const same = (a, b) => [a === b, a !== b, a == b, a != b];
$effect.root(() => { $inspect(n, o.list.length).with((type, a, b) => { log(type, a, b); }); });
export function change() { n++; o.list.push(2); }
export function trace() { $inspect.trace((log('label'), 'x')); return n; }
export function used() { log((o.x = 1) + (o.y ??= 2), same(o, o), same(1, '1')); let k; k = o.z = { a: 1 }; log(k.a, o.z.a); }
export function checks() { console.debug(1, o); console?.info?.(o.list); console['debug'](o); console.debug(n, given); log(o === given, o != given, o === o, o == n, n !== 1); }
export async function waits() { n += await wait(1); for await (const x of [wait('a'), 'b']) log(x); log(n, await (async () => await wait('in'))()); }
