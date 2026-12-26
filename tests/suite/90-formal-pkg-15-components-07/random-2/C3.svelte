<svelte:options runes={false} />

<script>
	import { getContext, hasContext } from 'svelte';
	import { run } from './run.js';
	import { f1 } from './helpers.svelte.js';
	import C4 from './C4.svelte';

	run(8, () => getContext('b'));
	run(9, () => hasContext('c'));
	f1();
</script>

<C4 />
