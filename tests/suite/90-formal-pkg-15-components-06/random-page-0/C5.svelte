<script>
	import { getAllContexts } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => x[3]());
	$effect(() => keep(5, getAllContexts()));
</script>
