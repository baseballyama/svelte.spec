<script>
	import { getAllContexts, setContext } from 'svelte';
	import { reset, run } from './run.js';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';

	reset();
	run(99, () => getAllContexts());
	run(99, () => setContext('c', 1));
	run(99, () => setContext('a', 1));
	run(99, () => getAllContexts());
</script>

<C1 />
<C5 />
