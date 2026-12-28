import { log } from './log.js';
let n = $state(0);
const wait = (x) => new Promise((f) => f(x));
$effect.root(() => { $effect(() => { log('effect', n); }); });
const top = await wait('top');
log(top);
export async function add(k) { log('start'); n += await wait(k); log('after', n); return n; }
export async function order() { const p = add(1); log('sync', p); log(await p); for (const x of [1, 2]) n += await wait(x); for await (const y of [wait('a'), 'b']) log(y); }
export async function fails() { try { await Promise.reject(new Error('no')); } catch (e) { log(e); } finally { log(await 'finally'); } throw new TypeError('late'); }
export async function chain() { log(await wait(1).then((x) => x + 1).then((x) => { throw new Error(x); }).then(null, (e) => e.message)); }
