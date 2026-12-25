<script>
	import { getAllContexts } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => x[2](x[8]));
	run(10, () => ({}));
	run(99, () => getAllContexts());
</script>
