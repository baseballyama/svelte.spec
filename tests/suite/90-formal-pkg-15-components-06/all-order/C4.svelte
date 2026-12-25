<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => getAllContexts());
	run(99, () => setContext('b', null));
	run(99, () => getAllContexts());
</script>
