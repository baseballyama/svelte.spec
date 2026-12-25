<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { keep, run, x } from './run.js';
	import C5 from './C5.svelte';

	run(99, () => getContext('a'));
	run(99, () => hasContext('a'));
	run(99, () => x[3]());
	run(99, () => x[1]());
	$effect(() => keep(4, getAllContexts()));
</script>

<C5 />
