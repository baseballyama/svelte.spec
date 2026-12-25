<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => setContext('a', x[8]));
	run(10, () => [...getAllContexts().keys()][2]);
</script>
