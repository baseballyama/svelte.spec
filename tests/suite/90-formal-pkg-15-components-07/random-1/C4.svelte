<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { run, say } from './run.js';
	import { f2 } from './helpers.svelte.js';

	run(11, () => onDestroy(() => {
		say(10);
	}));
	f2();
</script>
