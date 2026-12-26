<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C7 from './C7.svelte';

	run(8, () => setContext('own', 4));
	run(9, () => getAllContexts());
</script>

<C7 />
