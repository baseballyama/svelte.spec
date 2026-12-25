<script>
	import { hasContext, setContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => hasContext(0));
	run(99, () => setContext('a', 1));
	run(99, () => setContext('a', 2));
</script>
