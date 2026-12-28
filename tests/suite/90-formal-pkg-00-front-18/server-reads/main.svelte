<script>
	import { setContext } from 'svelte';
	import { reset, run } from './run.js';
	import C1 from './C1.svelte';
	import C6 from './C6.svelte';

	reset();
	run(99, () => setContext('a', 1));
	run(99, () => setContext('b', undefined));
</script>

<C1 />
<C6 />
