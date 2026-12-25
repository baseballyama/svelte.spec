<script>
	import { getAllContexts, getContext } from 'svelte';
	import { keep, run } from './run.js';

	run(99, () => getContext('a'));
	$effect(() => keep(7, getAllContexts()));
</script>
