<svelte:options runes={false} />

<script>
	import { getContext, onDestroy } from 'svelte';
	import { run, say } from './run.js';
	import { f4 } from './helpers.svelte.js';

	run(18, () => onDestroy(() => {
		say(17);
	}));
	run(19, () => getContext('b'));
	f4();
</script>
