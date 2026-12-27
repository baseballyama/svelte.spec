import { log } from './log.js';
let deep = $state({ n: 1, in: { t: 'x' } }), raw = $state.raw({ n: 1 }), plain = 'p';
const given = { n: 5, in: { t: 'y' } };
const none = $state();
const sum = $derived(deep.n + raw.n);
const text = $derived.by(() => sum + deep.in.t);
log(sum);
log(none === undefined);
$effect.root(() => { $effect(() => { log(text); }); });
$effect.root(() => { $effect(() => log('raw ' + raw.n + plain)); });
deep.n += 10;
log(text);
export function replace() { deep = given; log(deep === given); log(deep.n + given.in.t); return sum; }
export function inside(t) { deep.in.t = t; plain += t; log(given.in.t); log(text); }
export function rawer(n) { raw = { n: n }; log(sum); }
export { inside as 'in side' };
