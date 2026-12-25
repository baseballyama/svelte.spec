<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C3 from './C3.svelte';

	run(99, () => setContext('b', 3));
	run(99, () => setContext('z', 3));
	run(99, () => setContext('c', undefined));
	run(99, () => getAllContexts());
</script>

<C3 />
