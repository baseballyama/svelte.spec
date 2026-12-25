<script>
	import { getAllContexts } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => x[2](1));
	run(99, () => x[1]());
	$effect(() => keep(1, getAllContexts()));
</script>
