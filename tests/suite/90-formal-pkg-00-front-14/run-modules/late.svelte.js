import { log } from './log.js';
import { obj } from './right.svelte.js';
import { up } from './count.svelte.js';
log('late');
obj.v = 'late';
up(100);
$effect.root(() => { $effect(() => { log('watch ' + obj.v); }); });
