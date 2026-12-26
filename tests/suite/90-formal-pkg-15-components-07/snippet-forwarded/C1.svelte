<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run, text } from './run.js';
	import { states } from './state.svelte.js';
	import C2 from './C2.svelte';

	let { children } = $props();
	run(1, () => setContext('a', 1));
	run(2, () => setContext('b', 1));
</script>

<C2>
	{@render children?.()}
	{text(() => {
		states.now[1];
		run(5, () => getAllContexts());
	})}
</C2>
