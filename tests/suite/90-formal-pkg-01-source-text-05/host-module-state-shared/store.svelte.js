import { item, log, show } from './log.js';
item('store.svelte.js', 'module', 0);
export const store = $state({ n: 1, in: { t: 'x' } });
item('store.svelte.js', 'module', 1);
export function reset() { store.n = 0; }
item('store.svelte.js', 'module', 2);
let count = $state(5);
item('store.svelte.js', 'module', 3);
export function bump() { count += 1; }
item('store.svelte.js', 'module', 4);
export function read() { return count; }
item('store.svelte.js', 'module', 5);
export const view = $state({ store: store });
