<script>
	import { getAllContexts } from 'svelte';
	import { run, x } from './run.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';

	run(99, () => getAllContexts());
	run(99, () => x[2](2));
</script>

<C4 />
<C5 />
