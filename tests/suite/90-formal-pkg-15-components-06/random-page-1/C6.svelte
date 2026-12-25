<script>
	import { getContext, setContext } from 'svelte';
	import { run, x } from './run.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';

	run(99, () => getContext(x[1]));
	run(99, () => x[5]());
	run(99, () => setContext(0, x[0]));
</script>

<C7 />
<C8 />
