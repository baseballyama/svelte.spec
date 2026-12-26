<svelte:options runes={false} />

<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { run } from './run.js';
	import { f4 } from './helpers.svelte.js';

	run(17, () => setContext('a', 2));
	f4();
	run(24, () => onMount(() => {
		run(23, () => getContext('a'));
	}));
</script>
