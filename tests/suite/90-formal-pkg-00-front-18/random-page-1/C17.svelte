<script>
	import { getAllContexts, getContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => getAllContexts());
	run(99, () => getContext(x[9]));
	run(99, () => getAllContexts());
</script>
