<svelte:options runes={true} />

<script>
	import { getContext, setContext } from 'svelte';
	import { run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f5 } from './helpers.svelte.js';

	let { children } = $props();
	run(11, () => setContext('a', 1));
	f5();
</script>

{@render children?.()}
{text(() => {
	states.now[1];
	run(14, () => getContext('b'));
})}
{text(() => {
	states.now[0];
	run(15, () => getContext('c'));
})}
