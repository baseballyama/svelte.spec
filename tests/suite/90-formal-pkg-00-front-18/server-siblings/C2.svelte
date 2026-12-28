<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => setContext('b', 2));
	run(99, () => setContext('c', 2));
	run(99, () => getAllContexts());
</script>
