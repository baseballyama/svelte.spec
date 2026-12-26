<svelte:options runes={true} />

<script>
	import { getAllContexts } from 'svelte';
	import { act, run } from './run.js';
	import { states } from './state.svelte.js';
	import { f3 } from './helpers.svelte.js';

	let { children } = $props();
	f3();
</script>

{@render children?.()}
{@render children?.()}
<i use:act={() => {
	states.now[1];
	run(4, () => getAllContexts());
}}></i>
