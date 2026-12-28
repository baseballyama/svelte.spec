import { log } from './log.js';
const given = { n: 1 };
let o = $state(given), raw = $state.raw([1]), { a, ...rest } = $state({ a: 1, b: 2 });
let double = $derived((log('double'), o.n * 2));
class Box { v = $state(1); #w = $state.raw(2); twice = $derived(this.v * 2); constructor() { this.late = $state(5); } get w() { return this.#w++; } }
const box = new Box();
$effect.root((log('no'), () => { log('no'); }))();
log(o === given, double, a++, a, rest, $effect.tracking(), $state.snapshot(o) === o, $state.eager(raw));
o = { n: 5 };
box.v += 1;
log(double, given.n, box.v, box.twice, box.w, box.w, box.late);
