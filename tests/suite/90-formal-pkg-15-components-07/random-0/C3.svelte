<svelte:options runes={true} />

<script>
	import { getAllContexts } from 'svelte';
	import { run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f3 } from './helpers.svelte.js';
	import C4 from './C4.svelte';

	let { children } = $props();
	f3();
</script>

<C4 />
{@render children?.()}
{text(() => {
	states.now[1];
	run(16, () => getAllContexts());
})}
