<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { run } from './run.js';
	import { f1 } from './helpers.svelte.js';

	run(1, () => setContext('b', 2));
	run(2, () => getAllContexts());
	await Promise.resolve();
	run(3, () => setContext('a', 3));
	f1();
	run(5, () => getAllContexts());
	await Promise.resolve();
	run(6, () => setContext('b', 4));
	run(7, () => getContext('b'));
</script>
