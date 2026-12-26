<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import { states } from './state.svelte.js';
	import C3 from './C3.svelte';

	run(3, () => setContext('own', 2));
	run(4, () => getAllContexts());
	$effect(() => {
		states.now[1];
		run(2, () => getAllContexts());
	});
</script>

<C3 />
