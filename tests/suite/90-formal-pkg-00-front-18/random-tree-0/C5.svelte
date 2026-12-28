<script>
	import { setContext } from 'svelte';
	import { run, x } from './run.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';

	run(99, () => setContext(NaN, undefined));
	run(99, () => setContext(-0, undefined));
	run(99, () => setContext(NaN, x[0]));
</script>

<C6 />
<C7 />
