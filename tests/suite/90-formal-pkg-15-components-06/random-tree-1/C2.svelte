<script>
	import { getContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => x[2](x[0]));
	run(99, () => getContext(0));
</script>
