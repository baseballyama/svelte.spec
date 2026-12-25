<script>
	import { setContext } from 'svelte';
	import { run, x } from './run.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';

	run(99, () => x[6](undefined));
	run(99, () => setContext(0, x[9]));
	run(99, () => x[5]());
</script>

<C2 />
<C3 />
