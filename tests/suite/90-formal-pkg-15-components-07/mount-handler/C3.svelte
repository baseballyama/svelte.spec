<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C4 from './C4.svelte';

	run(2, () => setContext('own', 3));
	run(3, () => getAllContexts());
</script>

<C4 />
