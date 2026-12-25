<script>
	import { run, x } from './run.js';
	import C6 from './C6.svelte';

	run(99, () => x[6](x[0]));
	run(99, () => x[6](1));
	run(99, () => x[5]());
</script>

<C6 />
