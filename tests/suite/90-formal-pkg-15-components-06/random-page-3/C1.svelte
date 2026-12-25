<script>
	import { getAllContexts } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => x[7]());
	$effect(() => keep(1, getAllContexts()));
</script>
