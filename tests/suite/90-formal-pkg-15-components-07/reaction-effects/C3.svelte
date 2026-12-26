<svelte:options runes={true} />

<script>
	import { getAllContexts } from 'svelte';
	import { run } from './run.js';
	import { states } from './state.svelte.js';

	$effect(() => {
		states.now[1];
		run(15, () => getAllContexts());
	});
</script>
