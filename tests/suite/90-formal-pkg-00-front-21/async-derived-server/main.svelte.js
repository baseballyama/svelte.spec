import { log } from './log.js';
let n = $state(2);
const wait = (x) => new Promise((f) => f(x));
const d = $derived((log('compute', n), await wait(n * 2)));
const { a, b = 3 } = $derived(await wait({ a: 1 }));
log(d, a, b);
