<script>
	import { getAllContexts, hasContext } from 'svelte';
	import { run, x } from './run.js';
	import C3 from './C3.svelte';

	run(99, () => getAllContexts());
	run(99, () => hasContext(x[1]));
	run(10, () => [...getAllContexts().values()][1]);
</script>

<C3 />
