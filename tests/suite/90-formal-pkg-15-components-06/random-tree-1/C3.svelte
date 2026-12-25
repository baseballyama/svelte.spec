<script>
	import { setContext } from 'svelte';
	import { run, x } from './run.js';
	import C4 from './C4.svelte';

	run(99, () => setContext('a', 'v'));
	run(99, () => x[5]());
</script>

<C4 />
