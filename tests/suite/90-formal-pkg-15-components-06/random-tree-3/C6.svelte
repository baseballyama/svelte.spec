<script>
	import { setContext } from 'svelte';
	import { run } from './run.js';
	import C7 from './C7.svelte';

	run(99, () => setContext('a', 1));
</script>

<C7 />
