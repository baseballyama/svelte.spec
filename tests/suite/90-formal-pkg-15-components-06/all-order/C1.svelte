<script>
	import { setContext } from 'svelte';
	import { run } from './run.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';

	run(99, () => setContext('z', 2));
	run(99, () => setContext('a', 2));
</script>

<C2 />
<C4 />
