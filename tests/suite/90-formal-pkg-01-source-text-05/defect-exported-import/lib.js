import { item, log, show } from './log.js';
item('lib.js', 'module', 0);
export let value = 1;
item('lib.js', 'module', 1);
export function next() { value += 1; }
