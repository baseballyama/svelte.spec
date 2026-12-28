<script>
	import { getContext, hasContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => getContext('a'));
	run(99, () => hasContext('a'));
	run(99, () => x[1]());
	run(99, () => getContext('c'));
	run(99, () => hasContext('c'));
</script>
