<script>
	import { hasContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => x[6]('v'));
	run(99, () => hasContext(0));
</script>
