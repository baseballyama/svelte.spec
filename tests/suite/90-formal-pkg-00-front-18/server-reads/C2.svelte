<script>
	import { getContext, hasContext } from 'svelte';
	import { run } from './run.js';
	import C3 from './C3.svelte';

	run(99, () => getContext('a'));
	run(99, () => hasContext('a'));
	run(99, () => getContext('b'));
	run(99, () => hasContext('b'));
	run(99, () => getContext('c'));
	run(99, () => hasContext('c'));
</script>

<C3 />
