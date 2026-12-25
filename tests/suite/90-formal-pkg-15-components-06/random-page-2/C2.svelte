<script>
	import { getAllContexts } from 'svelte';
	import { keep, run, x } from './run.js';
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';

	run(99, () => x[5]());
	$effect(() => keep(2, getAllContexts()));
</script>

<C3 />
<C6 />
