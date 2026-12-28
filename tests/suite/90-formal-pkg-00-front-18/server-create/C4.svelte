<script>
	import { getAllContexts } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => x[1]());
	run(99, () => x[6](3));
	run(99, () => getAllContexts());
</script>
