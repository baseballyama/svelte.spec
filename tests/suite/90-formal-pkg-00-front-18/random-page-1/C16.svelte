<script>
	import { hasContext, setContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => setContext(-0, 2));
	run(99, () => hasContext('a'));
</script>
