import { log } from './log.js';
let total = $state(0);
function* count(to) { try { for (let i = 0; i < to; i++) { const got = yield i; if (got) total += got; } return 'end'; } finally { log('closed', to); } }
function* all() { log('result', yield* count(2)); yield* ['x', 'y']; }
const own = { *[Symbol.iterator]() { yield 1; yield 2; } };
$effect.root(() => { $effect(() => { log('total', total); }); });
export function manual() { const g = count(3); log(g.next(), g.next(10), g.next(5), g.next(1), g.next()); }
export function use() { log([...all()], Array.from(own), Math.max(...own)); }
export function exit() { for (const x of count(5)) { if (x === 1) break; } const [a] = count(7); const [, , , d = 'd'] = own; log(a, d); let [p, ...q] = all(); log(p, q); }
export function returned() { const g = count(2); g.next(); log(g.return('r'), g.next()); for (const x of 5) log(x); }
