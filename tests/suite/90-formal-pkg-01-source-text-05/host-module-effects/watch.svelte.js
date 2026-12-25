import { item, log, show } from './log.js';
item('watch.svelte.js', 'module', 0);
import { box as watched } from './state.svelte.js';
item('watch.svelte.js', 'module', 1);
$effect.root(() => {
	$effect(() => void show('watch.svelte.js', 0, watched.v));
});
item('watch.svelte.js', 'module', 2);
log('watch');
item('watch.svelte.js', 'module', 3);
$effect.root(() => {
	$effect(() => void show('watch.svelte.js', 1, watched.in.t + watched.v));
});
item('watch.svelte.js', 'module', 4);
watched.v = 2;
