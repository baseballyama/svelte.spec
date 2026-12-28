<script>
	import { getAllContexts } from 'svelte';
	import { run, x } from './run.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';

	run(10, () => [...getAllContexts().values()][2]);
	run(99, () => x[3]());
</script>

<C13 />
<C14 />
