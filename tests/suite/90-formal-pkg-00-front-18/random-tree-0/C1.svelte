<script>
	import { run, x } from './run.js';
	import C2 from './C2.svelte';

	run(99, () => x[1]());
	run(99, () => x[3]());
</script>

<C2 />
