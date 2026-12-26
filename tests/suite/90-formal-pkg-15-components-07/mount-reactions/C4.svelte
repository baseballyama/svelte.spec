<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C5 from './C5.svelte';

	run(6, () => setContext('own', 3));
	run(7, () => getAllContexts());
</script>

<C5 />
