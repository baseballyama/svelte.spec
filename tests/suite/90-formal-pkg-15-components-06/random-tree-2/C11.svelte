<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run } from './run.js';
	import C12 from './C12.svelte';

	run(99, () => getAllContexts());
	run(99, () => setContext('a', 2));
</script>

<C12 />
