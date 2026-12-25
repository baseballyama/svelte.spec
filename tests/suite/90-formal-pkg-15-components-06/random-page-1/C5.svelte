<script>
	import { setContext } from 'svelte';
	import { run, x } from './run.js';
	import C6 from './C6.svelte';

	run(99, () => x[2](x[0]));
	run(99, () => setContext('a', 1));
	run(99, () => x[5]());
</script>

<C6 />
