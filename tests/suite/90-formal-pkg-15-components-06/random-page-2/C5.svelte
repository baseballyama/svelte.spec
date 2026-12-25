<script>
	import { getAllContexts } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => x[5]());
	$effect(() => keep(5, getAllContexts()));
</script>
