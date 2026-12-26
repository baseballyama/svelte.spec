<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C10 from './C10.svelte';

	run(12, () => setContext('own', 5));
	run(13, () => getAllContexts());
</script>

<C10 />
