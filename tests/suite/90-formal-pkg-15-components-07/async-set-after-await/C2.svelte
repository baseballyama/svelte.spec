<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(8, () => setContext('b', 5));
	run(9, () => getAllContexts());
</script>
