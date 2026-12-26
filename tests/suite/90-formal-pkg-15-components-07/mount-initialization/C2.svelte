<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C3 from './C3.svelte';

	run(2, () => setContext('own', 2));
	run(3, () => getAllContexts());
</script>

<C3 />
