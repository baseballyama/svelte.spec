<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(11, () => setContext('a', 6));
	run(12, () => getAllContexts());
</script>
