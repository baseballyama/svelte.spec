<script>
	import { run, x } from './run.js';
	import C2 from './C2.svelte';

	run(99, () => x[6](x[0]));
</script>

<C2 />
