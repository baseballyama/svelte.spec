<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { reset, run } from './run.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	reset();
	run(99, () => setContext(-0, 'minus'));
	run(99, () => setContext(NaN, 1));
	run(99, () => getContext(0));
	run(99, () => hasContext(0));
	run(99, () => getContext(-0));
	run(99, () => hasContext(-0));
	run(99, () => getContext(0n));
	run(99, () => hasContext(0n));
	run(99, () => getContext(false));
	run(99, () => hasContext(false));
	run(99, () => getContext(''));
	run(99, () => hasContext(''));
</script>

<C1 />
<C2 />
