import { log } from './log.js';
import { state } from './a.svelte.js';
log('late', state.n);
export let x = 1;
x += 1;
export default x + 40;
