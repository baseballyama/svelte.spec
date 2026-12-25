<script>
	import { getAllContexts, hasContext } from 'svelte';
	import { run, x } from './run.js';

	run(9, () => [...getAllContexts().keys()][0]);
	run(99, () => hasContext(x[8]));
	run(8, () => ({}));
</script>
