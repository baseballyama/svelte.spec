<script>
	import { getAllContexts, setContext } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => x[2](x[10]));
	run(99, () => setContext('a', undefined));
	$effect(() => keep(3, getAllContexts()));
</script>
