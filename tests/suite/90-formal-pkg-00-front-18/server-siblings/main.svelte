<script>
	import { setContext } from 'svelte';
	import { reset, run } from './run.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';

	reset();
	run(99, () => setContext('c', 1));
</script>

<C1 />
<C3 />
<C5 />
