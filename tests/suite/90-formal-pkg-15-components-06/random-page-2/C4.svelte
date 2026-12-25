<script>
	import { getAllContexts, setContext } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => setContext(x[10], x[0]));
	run(99, () => x[1]());
	run(99, () => setContext(NaN, 2));
	$effect(() => keep(4, getAllContexts()));
</script>
