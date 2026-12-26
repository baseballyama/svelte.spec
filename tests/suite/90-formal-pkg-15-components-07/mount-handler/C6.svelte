<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C7 from './C7.svelte';

	run(9, () => setContext('own', 4));
	run(10, () => getAllContexts());
</script>

<C7 />
