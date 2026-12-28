<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { run, x } from './run.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';

	run(99, () => x[2](undefined));
	run(8, () => [...getAllContexts().keys()][0]);
	run(99, () => getContext(x[8]));
	run(99, () => hasContext(x[8]));
</script>

<C2 />
<C4 />
