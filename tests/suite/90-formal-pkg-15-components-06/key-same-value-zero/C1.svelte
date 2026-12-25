<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => setContext(0, 'plus'));
	run(99, () => setContext(NaN, NaN));
	run(99, () => getContext(-0));
	run(99, () => hasContext(-0));
	run(99, () => getContext(NaN));
	run(99, () => hasContext(NaN));
	run(99, () => getAllContexts());
</script>
