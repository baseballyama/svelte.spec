<script>
	import { getAllContexts } from 'svelte';
	import { keep, run } from './run.js';

	run(99, () => getAllContexts());
	$effect(() => keep(7, getAllContexts()));
</script>
