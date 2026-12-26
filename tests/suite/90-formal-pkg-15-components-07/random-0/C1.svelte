<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(35, () => setContext('b', 4));
	run(36, () => getAllContexts());
</script>
