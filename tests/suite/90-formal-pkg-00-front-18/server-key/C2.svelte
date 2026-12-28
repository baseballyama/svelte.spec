<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { run, x } from './run.js';

	run(1, () => ({}));
	run(99, () => getContext(x[1]));
	run(99, () => hasContext(x[1]));
	run(99, () => getAllContexts());
</script>
