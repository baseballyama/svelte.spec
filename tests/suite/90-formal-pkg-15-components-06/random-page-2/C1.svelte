<script>
	import { getAllContexts, getContext } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => getContext(0));
	run(99, () => x[6](undefined));
	run(99, () => getAllContexts());
	$effect(() => keep(1, getAllContexts()));
</script>
