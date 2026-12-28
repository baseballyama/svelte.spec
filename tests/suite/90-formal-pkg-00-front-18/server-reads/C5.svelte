<script>
	import { getContext, hasContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => getContext('a'));
	run(99, () => hasContext('a'));
</script>
