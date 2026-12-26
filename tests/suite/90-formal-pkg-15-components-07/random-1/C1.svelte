<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(52, () => setContext('b', 4));
	run(53, () => getAllContexts());
</script>
