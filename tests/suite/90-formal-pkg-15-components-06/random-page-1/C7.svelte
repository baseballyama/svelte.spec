<script>
	import { getAllContexts } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => x[5]());
	run(99, () => x[6](1));
	run(8, () => [...getAllContexts().values()][0]);
</script>
