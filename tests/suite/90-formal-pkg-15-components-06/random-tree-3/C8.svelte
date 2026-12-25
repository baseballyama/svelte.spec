<script>
	import { setContext } from 'svelte';
	import { run, x } from './run.js';
	import C9 from './C9.svelte';
	import C11 from './C11.svelte';

	run(99, () => setContext(NaN, 2));
	run(99, () => x[1]());
</script>

<C9 />
<C11 />
