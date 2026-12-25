import { item, log, show } from './log.js';
item('late.svelte.js', 'module', 0);
import { box } from './state.svelte.js';
item('late.svelte.js', 'module', 1);
$effect.root(() => {
	$effect(() => void show('late.svelte.js', 0, box.in.t));
});
item('late.svelte.js', 'module', 2);
log(box.v);
