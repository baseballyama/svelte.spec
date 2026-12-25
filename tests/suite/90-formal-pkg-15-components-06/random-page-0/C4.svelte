<script>
	import { getAllContexts } from 'svelte';
	import { keep, run, x } from './run.js';
	import C5 from './C5.svelte';

	run(8, () => x[8][0]);
	$effect(() => keep(4, getAllContexts()));
</script>

<C5 />
