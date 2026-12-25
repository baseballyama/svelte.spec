import { item, log, show } from './log.js';
item('lib.js', 'module', 0);
export let value = 'v';
item('lib.js', 'module', 1);
export function bump() { value += '!'; }
item('lib.js', 'module', 2);
export default 'default of lib';
item('lib.js', 'module', 3);
export { count as fromAll } from './All.svelte';
