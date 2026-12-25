<script>
	import { getAllContexts } from 'svelte';
	import { run, x } from './run.js';
	import C4 from './C4.svelte';

	run(99, () => x[7]());
	run(99, () => x[5]());
	run(8, () => [...getAllContexts().keys()][2]);
</script>

<C4 />
