<svelte:options runes={true} />

<script>
	import { getContext, hasContext } from 'svelte';
	import { run } from './run.js';
	import { states } from './state.svelte.js';

	run(11, () => getContext('a'));
	run(12, () => getContext('b'));
	run(13, () => hasContext('c'));
	$effect(() => {
		states.now[0];
		run(14, () => getContext('a'));
	});
</script>
