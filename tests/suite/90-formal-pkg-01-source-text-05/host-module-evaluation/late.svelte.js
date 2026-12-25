import { item, log, show } from './log.js';
item('late.svelte.js', 'module', 0);
import { obj } from './right.svelte.js';
item('late.svelte.js', 'module', 1);
log('late');
item('late.svelte.js', 'module', 2);
obj.v = 'changed by late';
