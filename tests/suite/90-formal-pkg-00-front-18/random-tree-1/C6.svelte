<script>
	import { getContext, hasContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => getContext(x[10]));
	run(99, () => hasContext(x[8]));
</script>
