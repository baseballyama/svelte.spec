<script>
	import { getAllContexts, hasContext } from 'svelte';
	import { run } from './run.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';

	run(99, () => getAllContexts());
	run(99, () => hasContext(0));
</script>

<C3 />
<C4 />
