<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { run, x } from './run.js';
	import C2 from './C2.svelte';

	run(99, () => getContext('a'));
	run(99, () => hasContext('a'));
	run(99, () => x[3]());
	run(99, () => x[1]());
	run(99, () => setContext('a', 2));
	run(99, () => setContext('b', 2));
</script>

<C2 />
