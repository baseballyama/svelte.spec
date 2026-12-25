<script>
	import { getAllContexts, setContext } from 'svelte';
	import { keep, run } from './run.js';
	import C3 from './C3.svelte';

	run(99, () => setContext('b', 1));
	$effect(() => keep(2, getAllContexts()));
</script>

<C3 />
