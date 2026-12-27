import { log } from './log.js';
import { count as n } from './count.svelte.js';
import value, * as left from './left.svelte.js';
import { obj, again, set } from './right.svelte.js';
log('main');
log(n + ' ' + value + ' ' + left.count + ' ' + obj.v);
log(obj === again);
export * from './right.svelte.js';
export * as counts from './count.svelte.js';
export { default as value } from './left.svelte.js';
export function show() { log(n + ' ' + left.count + ' ' + obj.v + ' ' + again.v); }
export const load = () => import('./late.svelte.js');
