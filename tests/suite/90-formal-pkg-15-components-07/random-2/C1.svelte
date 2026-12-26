<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(36, () => setContext('b', 5));
	run(37, () => getAllContexts());
</script>
