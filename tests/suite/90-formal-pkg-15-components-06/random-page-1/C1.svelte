<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { run, x } from './run.js';
	import C2 from './C2.svelte';

	run(99, () => getAllContexts());
	run(99, () => setContext(NaN, x[0]));
	run(99, () => getContext('b'));
</script>

<C2 />
