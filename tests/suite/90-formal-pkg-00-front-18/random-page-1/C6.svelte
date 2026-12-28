<script>
	import { setContext } from 'svelte';
	import { run, x } from './run.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';

	run(99, () => x[7]());
	run(99, () => setContext(x[8], 1));
</script>

<C7 />
<C8 />
