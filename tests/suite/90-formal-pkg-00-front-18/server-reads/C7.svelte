<script>
	import { getContext, hasContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => getContext('c'));
	run(99, () => hasContext('c'));
</script>
