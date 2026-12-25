import { item, log, show } from './log.js';
item('counter.svelte.js', 'module', 0);
log('counter');
item('counter.svelte.js', 'module', 1);
export let n = 1;
item('counter.svelte.js', 'module', 2);
let hidden = $state(1);
item('counter.svelte.js', 'module', 3);
const double = $derived(hidden + hidden);
item('counter.svelte.js', 'module', 4);
export function up(by) { n += by; hidden += by; return double; }
item('counter.svelte.js', 'module', 5);
export function twice() { return double; }
