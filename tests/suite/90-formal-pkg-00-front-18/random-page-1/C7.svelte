<script>
	import { setContext } from 'svelte';
	import { run, x } from './run.js';

	run(99, () => setContext(0, x[8]));
	run(9, () => x[8][1]);
</script>
