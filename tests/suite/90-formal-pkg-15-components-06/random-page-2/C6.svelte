<script>
	import { getAllContexts, setContext } from 'svelte';
	import { keep, run, x } from './run.js';
	import C7 from './C7.svelte';

	run(99, () => getAllContexts());
	run(99, () => setContext(NaN, 2));
	run(99, () => x[6]('v'));
	$effect(() => keep(6, getAllContexts()));
</script>

<C7 />
