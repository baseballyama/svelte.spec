<script>
	import { getContext, hasContext } from 'svelte';
	import { run, x } from './run.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';

	run(99, () => getContext(x[1]));
	run(99, () => x[5]());
	run(99, () => hasContext('a'));
</script>

<C5 />
<C6 />
