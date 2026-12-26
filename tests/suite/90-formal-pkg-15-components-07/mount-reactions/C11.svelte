<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C12 from './C12.svelte';

	run(16, () => setContext('own', 6));
	run(17, () => getAllContexts());
</script>

<C12 />
