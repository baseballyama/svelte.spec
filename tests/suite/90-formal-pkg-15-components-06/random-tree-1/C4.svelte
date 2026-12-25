<script>
	import { hasContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => hasContext('a'));
	run(99, () => x[2](x[0]));
</script>
