<svelte:options runes={true} />

<script>
	import { setContext } from 'svelte';
	import { deriveds, run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f3 } from './helpers.svelte.js';

	let { children } = $props();
	run(25, () => setContext('b', 3));
	run(26, () => setContext('c', 4));
</script>

{@render children?.()}
{@render children?.()}
{text(() => {
	states.now[1];
	f3();
	deriveds[0]?.();
})}
