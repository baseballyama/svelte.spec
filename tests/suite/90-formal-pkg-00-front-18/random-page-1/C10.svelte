<script>
	import { getContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => getContext(x[8]));
</script>
