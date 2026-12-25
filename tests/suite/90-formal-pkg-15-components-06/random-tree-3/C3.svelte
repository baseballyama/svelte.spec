<script>
	import { run, x } from './run.js';
	import C4 from './C4.svelte';

	run(99, () => x[1]());
	run(99, () => x[7]());
</script>

<C4 />
