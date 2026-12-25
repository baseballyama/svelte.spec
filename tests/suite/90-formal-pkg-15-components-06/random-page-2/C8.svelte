<script>
	import { getAllContexts, getContext } from 'svelte';
	import { keep, run } from './run.js';
	import C9 from './C9.svelte';

	run(99, () => getContext(-0));
	$effect(() => keep(8, getAllContexts()));
</script>

<C9 />
