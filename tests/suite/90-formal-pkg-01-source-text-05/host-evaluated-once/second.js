import { item, log, show } from './log.js';
item('second.js', 'module', 0);
import C from './Counter.svelte';
item('second.js', 'module', 1);
log('second');
item('second.js', 'module', 2);
export default C;
