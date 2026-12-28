<script>
	import { setContext } from 'svelte';
	import { run } from './run.js';
	import C4 from './C4.svelte';

	run(99, () => setContext('a', 3));
</script>

<C4 />
