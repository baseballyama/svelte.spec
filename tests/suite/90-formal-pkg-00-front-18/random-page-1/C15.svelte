<script>
	import { hasContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => hasContext(NaN));
</script>
