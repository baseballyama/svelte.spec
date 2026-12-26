<svelte:options runes={true} />

<script>
	import { getAllContexts } from 'svelte';
	import { run } from './run.js';

	run(11, () => getAllContexts());
</script>
