<script>
	import { getAllContexts } from 'svelte';
	import { run } from './run.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';

	run(99, () => getAllContexts());
</script>

<C2 />
<C3 />
