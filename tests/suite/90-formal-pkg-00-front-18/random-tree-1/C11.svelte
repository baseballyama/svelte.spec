<script>
	import { getContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => getContext('b'));
	run(99, () => x[5]());
	run(99, () => x[3]());
</script>
