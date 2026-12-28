<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C2 from './C2.svelte';

	run(99, () => setContext('a', 1));
	run(99, () => setContext('b', 1));
	run(99, () => getAllContexts());
</script>

<C2 />
