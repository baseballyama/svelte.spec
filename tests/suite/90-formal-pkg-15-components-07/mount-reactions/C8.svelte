<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C9 from './C9.svelte';

	run(13, () => setContext('own', 5));
	run(14, () => getAllContexts());
</script>

<C9 />
