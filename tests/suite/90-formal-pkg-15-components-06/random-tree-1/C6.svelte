<script>
	import { getContext } from 'svelte';
	import { run, x } from './run.js';
	import C7 from './C7.svelte';

	run(9, () => x[9][1]);
	run(99, () => getContext(-0));
</script>

<C7 />
