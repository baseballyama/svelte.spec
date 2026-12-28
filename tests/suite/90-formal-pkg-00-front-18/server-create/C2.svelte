<script>
	import { setContext } from 'svelte';
	import { run, x } from './run.js';
	import C3 from './C3.svelte';

	run(99, () => x[1]());
	run(99, () => x[3]());
	run(99, () => x[5]());
	run(99, () => x[7]());
	run(99, () => setContext(x[8], 'by setContext'));
	run(99, () => x[1]());
</script>

<C3 />
