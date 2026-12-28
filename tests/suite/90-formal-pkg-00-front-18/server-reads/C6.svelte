<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { run } from './run.js';
	import C7 from './C7.svelte';

	run(99, () => getContext('a'));
	run(99, () => hasContext('a'));
	run(99, () => setContext('c', null));
</script>

<C7 />
