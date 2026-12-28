<script>
	import { hasContext } from 'svelte';
	import { run, x } from './run.js';
	import C6 from './C6.svelte';

	run(99, () => hasContext(x[1]));
</script>

<C6 />
