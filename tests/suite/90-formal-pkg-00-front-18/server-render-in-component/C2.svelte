<script>
	import { getAllContexts } from 'svelte';
	import { run } from './run.js';

	run(99, () => getAllContexts());
</script>
