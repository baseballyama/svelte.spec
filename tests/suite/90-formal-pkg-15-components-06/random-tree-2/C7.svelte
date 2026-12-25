<script>
	import { getAllContexts } from 'svelte';
	import { run, x } from './run.js';
	import C8 from './C8.svelte';
	import C11 from './C11.svelte';

	run(99, () => x[1]());
	run(8, () => [...getAllContexts().values()][2]);
</script>

<C8 />
<C11 />
