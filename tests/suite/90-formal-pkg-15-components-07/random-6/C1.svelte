<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(43, () => setContext('b', 5));
	run(44, () => getAllContexts());
</script>
