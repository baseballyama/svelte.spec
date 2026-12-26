<svelte:options runes={true} />

<script>
	import * as svelte from 'svelte';
	import { run, say } from './run.js';
	import { f4 } from './helpers.svelte.js';

	f4();
	run(19, () => svelte.afterUpdate(() => {
		say(18);
	}));
</script>
