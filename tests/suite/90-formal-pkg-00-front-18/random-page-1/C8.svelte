<script>
	import { getAllContexts } from 'svelte';
	import { run } from './run.js';

	run(9, () => [...getAllContexts().keys()][0]);
</script>
