<script>
	import { getAllContexts } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => getAllContexts());
	run(99, () => x[6](1));
	$effect(() => keep(11, getAllContexts()));
</script>
