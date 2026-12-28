<script>
	import { getAllContexts } from 'svelte';
	import { run } from './run.js';
	import C4 from './C4.svelte';

	run(99, () => getAllContexts());
</script>

<C4 />
