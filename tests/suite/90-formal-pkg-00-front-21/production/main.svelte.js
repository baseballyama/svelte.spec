import { log } from './log.js';
let n = $state(1);
$inspect(log('no'), n);
$inspect(log('no')).with((log('no'), () => {}));
export function f() { $inspect.trace(log('no')); n++; return log('f', n); }
const given = {};
let o = $state(given);
export async function g() { let k; k = o.z = { a: 1 }; log(k === o.z, o === given, k.a); console.debug(o); log(await k.a); }
