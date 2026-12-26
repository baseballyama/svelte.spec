<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(9, () => setContext('b', 3));
	run(10, () => getAllContexts());
</script>
