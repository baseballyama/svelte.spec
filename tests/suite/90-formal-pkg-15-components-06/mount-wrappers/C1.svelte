<script>
	import { getAllContexts, setContext } from 'svelte';
	import { keep, run } from './run.js';

	run(99, () => getAllContexts());
	run(99, () => setContext('c', null));
	$effect(() => keep(1, getAllContexts()));
</script>
