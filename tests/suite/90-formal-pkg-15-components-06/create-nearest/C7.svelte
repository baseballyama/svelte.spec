<script>
	import { run, x } from './run.js';
	import C8 from './C8.svelte';

	run(99, () => x[2]());
	run(99, () => x[3]());
	run(99, () => x[1]());
</script>

<C8 />
