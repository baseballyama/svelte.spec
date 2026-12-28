<script>
	import { run, x } from './run.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';

	run(99, () => x[7]());
</script>

<C4 />
<C5 />
