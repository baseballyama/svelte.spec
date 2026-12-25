<script>
	import { getAllContexts } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => x[1]());
	run(99, () => x[3]());
	$effect(() => keep(2, getAllContexts()));
</script>
