<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { run } from './run.js';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';

	run(99, () => getContext('a'));
	run(99, () => hasContext('a'));
	run(99, () => setContext('a', 2));
	run(99, () => getContext('a'));
	run(99, () => hasContext('a'));
</script>

<C2 />
<C5 />
