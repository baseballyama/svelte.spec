<script>
	import { getAllContexts, setContext } from 'svelte';
	import { keep, run } from './run.js';
	import C9 from './C9.svelte';

	run(99, () => setContext('c', 1));
	$effect(() => keep(8, getAllContexts()));
</script>

<C9 />
