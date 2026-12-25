<script>
	import { getAllContexts } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => getAllContexts());
	run(99, () => x[6](1));
</script>
