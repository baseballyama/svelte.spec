<script>
	import { hasContext, setContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => setContext(x[10], 1));
	run(99, () => hasContext(0));
</script>
