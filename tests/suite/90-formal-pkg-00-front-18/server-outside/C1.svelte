<script>
	import { getContext, setContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => setContext('a', 1));
	run(99, () => getContext('a'));
	run(99, () => x[2](1));
	run(99, () => x[1]());
	run(99, () => x[3]());
</script>
