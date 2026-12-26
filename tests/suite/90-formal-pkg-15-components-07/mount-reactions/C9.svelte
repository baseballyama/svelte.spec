<svelte:options runes={true} />

<script>
	import { getAllContexts } from 'svelte';
	import { run } from './run.js';

	run(15, () => getAllContexts());
</script>
