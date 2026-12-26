<svelte:options runes={true} />

<script>
	import { getAllContexts } from 'svelte';
	import { run } from './run.js';

	$effect(() => {
		run(4, () => getAllContexts());
	});
</script>
