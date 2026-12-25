<script>
	import { run, x } from './run.js';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';

	run(99, () => x[1]());
</script>

<C2 />
<C6 />
