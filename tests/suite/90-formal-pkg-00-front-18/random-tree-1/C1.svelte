<script>
	import { hasContext, setContext } from 'svelte';
	import { run, x } from './run.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';

	run(99, () => setContext(x[1], 2));
	run(99, () => hasContext('a'));
</script>

<C2 />
<C3 />
