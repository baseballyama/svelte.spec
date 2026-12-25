<script>
	import { run, x } from './run.js';
	import C10 from './C10.svelte';

	run(99, () => x[3]());
</script>

<C10 />
