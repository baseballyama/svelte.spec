<svelte:options runes={true} />

<script>
	import * as svelte from 'svelte';
	import { run, say } from './run.js';
	import { f5 } from './helpers.svelte.js';

	run(21, () => svelte.afterUpdate(() => {
		say(20);
	}));
	f5();
</script>
