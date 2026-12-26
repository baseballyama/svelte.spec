<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(23, () => setContext('b', 3));
	run(24, () => getAllContexts());
</script>
