<script>
	import { getAllContexts } from 'svelte';
	import { run, x } from './run.js';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';

	run(99, () => x[2](2));
	run(99, () => x[1]());
	run(99, () => getAllContexts());
</script>

<C3 />
<C5 />
