<script>
	import { hasContext } from 'svelte';
	import { run, x } from './run.js';

	run(9, () => ({}));
	run(99, () => hasContext(x[8]));
	run(99, () => x[2](x[0]));
</script>
