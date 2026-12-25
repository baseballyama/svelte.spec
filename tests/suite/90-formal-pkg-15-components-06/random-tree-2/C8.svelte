<script>
	import { run, x } from './run.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';

	run(99, () => x[5]());
</script>

<C9 />
<C10 />
