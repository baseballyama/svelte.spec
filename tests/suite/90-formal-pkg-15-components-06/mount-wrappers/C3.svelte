<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { keep, run, x } from './run.js';

	run(99, () => getContext('a'));
	run(99, () => hasContext('a'));
	run(99, () => x[1]());
	run(99, () => getAllContexts());
	$effect(() => keep(3, getAllContexts()));
</script>
