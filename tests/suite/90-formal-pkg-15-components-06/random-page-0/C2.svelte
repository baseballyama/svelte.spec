<script>
	import { getAllContexts, getContext } from 'svelte';
	import { keep, run, x } from './run.js';
	import C3 from './C3.svelte';

	run(99, () => x[2](x[10]));
	run(99, () => getContext(x[10]));
	$effect(() => keep(2, getAllContexts()));
</script>

<C3 />
