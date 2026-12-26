<svelte:options runes={true} />

<script>
	import { getAllContexts } from 'svelte';
	import { run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f3 } from './helpers.svelte.js';

	let { children } = $props();
	f3();
</script>

{@render children?.()}
{text(() => {
	states.now[0];
	run(13, () => getAllContexts());
})}
