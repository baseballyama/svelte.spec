<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => setContext('b', 3));
	run(99, () => getAllContexts());
</script>
