<script>
	import { getContext, setContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => x[5]());
	run(99, () => getContext(-0));
	run(99, () => setContext('a', 1));
</script>
