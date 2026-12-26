<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import { states } from './state.svelte.js';

	run(13, () => setContext('b', 3));
	$effect(() => {
		states.now[0];
		run(14, () => getAllContexts());
	});
</script>
