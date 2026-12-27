import { log } from './log.js';
import * as left from './left.svelte.js';
import { count as start } from './count.svelte.js';
log('right');
export const label = 'right' + start;
export const obj = $state({ v: start });
export { obj as again };
export function set(v) { obj.v = v; }
