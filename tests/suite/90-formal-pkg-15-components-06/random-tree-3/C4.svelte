<script>
	import { getAllContexts, getContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => getAllContexts());
	run(99, () => getContext(NaN));
</script>
