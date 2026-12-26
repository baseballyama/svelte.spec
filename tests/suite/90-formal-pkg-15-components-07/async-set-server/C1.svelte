<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { run } from './run.js';
	import { f1, f2 } from './helpers.svelte.js';

	run(1, () => setContext('b', 2));
	f1();
	run(3, () => getAllContexts());
	await Promise.resolve();
	run(4, () => setContext('a', 3));
	f2();
	run(6, () => getAllContexts());
	await Promise.resolve();
	run(7, () => setContext('b', 4));
	run(8, () => getContext('b'));
</script>
