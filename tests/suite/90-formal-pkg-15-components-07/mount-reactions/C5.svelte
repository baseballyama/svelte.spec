<svelte:options runes={true} />

<script>
	import { getAllContexts } from 'svelte';
	import { run } from './run.js';

	run(8, () => getAllContexts());
</script>
