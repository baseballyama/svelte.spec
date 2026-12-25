<script>
	import { run, x } from './run.js';
	import C2 from './C2.svelte';

	run(99, () => x[2](1));
	run(99, () => x[1]());
</script>

<C2 />
