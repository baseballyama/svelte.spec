<script>
	import { getAllContexts, hasContext } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => hasContext('b'));
	run(99, () => x[2](undefined));
	run(99, () => hasContext(-0));
	$effect(() => keep(1, getAllContexts()));
</script>
