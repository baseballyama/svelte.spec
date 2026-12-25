import { item, log, show } from './log.js';
item('state.svelte.js', 'module', 0);
let hidden = $state(1);
item('state.svelte.js', 'module', 1);
const double = $derived(hidden + hidden);
item('state.svelte.js', 'module', 2);
$effect.root(() => {
	$effect(() => void show('state.svelte.js', 0, double));
});
item('state.svelte.js', 'module', 3);
export const box = $state({ v: 1, in: { t: 'x' } });
item('state.svelte.js', 'module', 4);
log('state');
item('state.svelte.js', 'module', 5);
export function bump(by) { hidden += by; }
