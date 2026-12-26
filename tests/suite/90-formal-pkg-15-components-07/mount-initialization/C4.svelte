<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C5 from './C5.svelte';

	run(5, () => setContext('own', 3));
	run(6, () => getAllContexts());
</script>

<C5 />
