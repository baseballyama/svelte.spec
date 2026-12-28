<script>
	import { getAllContexts, getContext } from 'svelte';
	import { run } from './run.js';

	run(9, () => [...getAllContexts().keys()][0]);
	run(99, () => getContext('a'));
</script>
