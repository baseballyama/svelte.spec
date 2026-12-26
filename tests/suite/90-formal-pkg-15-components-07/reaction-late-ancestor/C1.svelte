<svelte:options runes={true} />

<script>
	import { getContext, hasContext } from 'svelte';
	import { run } from './run.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';

	$effect(() => {
		run(1, () => getContext('a'));
		run(2, () => hasContext('b'));
	});
</script>

<C2 />
<C3 />
