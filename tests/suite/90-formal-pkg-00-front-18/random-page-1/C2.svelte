<script>
	import { getContext } from 'svelte';
	import { run, x } from './run.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';

	run(99, () => x[2](2));
	run(99, () => getContext(x[9]));
</script>

<C3 />
<C4 />
