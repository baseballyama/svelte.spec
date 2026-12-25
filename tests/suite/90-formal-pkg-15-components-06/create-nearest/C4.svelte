<script>
	import { run, x } from './run.js';
	import C5 from './C5.svelte';

	run(99, () => x[1]());
	run(99, () => x[2](2));
	run(99, () => x[1]());
</script>

<C5 />
