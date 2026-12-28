<script>
	import { getAllContexts, getContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => getContext('a'));
	run(99, () => x[3]());
	run(99, () => x[1]());
	run(99, () => getAllContexts());
</script>
