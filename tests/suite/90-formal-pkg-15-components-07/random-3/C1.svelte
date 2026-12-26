<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(7, () => setContext('b', 2));
	run(8, () => getAllContexts());
</script>
