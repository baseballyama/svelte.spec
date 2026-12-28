<script>
	import { getContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => x[3]());
	run(99, () => getContext(x[8]));
	run(99, () => x[2](undefined));
</script>
