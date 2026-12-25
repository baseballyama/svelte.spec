<script>
	import { getAllContexts, setContext } from 'svelte';
	import { keep, run, x } from './run.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';

	run(99, () => setContext(NaN, x[9]));
	$effect(() => keep(3, getAllContexts()));
</script>

<C4 />
<C5 />
