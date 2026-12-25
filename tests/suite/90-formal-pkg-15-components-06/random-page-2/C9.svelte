<script>
	import { getAllContexts } from 'svelte';
	import { keep, run, x } from './run.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';

	run(99, () => x[2]('v'));
	$effect(() => keep(9, getAllContexts()));
</script>

<C10 />
<C11 />
