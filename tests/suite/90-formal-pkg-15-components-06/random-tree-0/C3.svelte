<script>
	import { getContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => getContext(NaN));
	run(99, () => x[1]());
	run(99, () => getContext(0));
</script>
