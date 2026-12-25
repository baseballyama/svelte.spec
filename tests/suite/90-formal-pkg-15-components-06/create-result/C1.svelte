<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	import { run, x } from './run.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';

	run(99, () => x[2]('value'));
	run(99, () => getAllContexts());
	run(8, () => [...getAllContexts().keys()][1]);
	run(9, () => [...getAllContexts().values()][1]);
	run(99, () => getContext(x[8]));
	run(99, () => hasContext(x[8]));
</script>

<C2 />
<C3 />
