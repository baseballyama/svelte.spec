import { log } from './log.js';
import * as self from './main.svelte.js';
export const o = { a: 1, b: { c: 'c' } };
let p = $state({ a: 1, b: { c: true } }), q = $state(9007199254740990);
let n = $state(), text = $state('');
const all = $derived(text + n + p.b.c + o);
const missing = $derived(o.none === p.none);
$effect.root(() => { $effect(() => { log(p.a + p + 'x'); }); });
log(o.a + p.a);
log(q + 2);
log(1 + o);
log(p + '');
log(true + 'x');
log('' + undefined);
log(o.none);
log(self.none);
log(self.o.b === o.b);
log(p.b === o.b);
log(p['b']['c']);
log('1' + 1 === 1 + '1');
log(1 === '1');
log(missing);
log(all);
export function add(v) { n = v; text += v; p.a += v; log(all); log(p.b.c + text); }
export function object() { n = o; text += o; p.a += o; log(all); }
