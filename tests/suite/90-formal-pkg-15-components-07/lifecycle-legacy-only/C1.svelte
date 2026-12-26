<svelte:options runes={false} />

<script>
	import { afterUpdate, beforeUpdate } from 'svelte';
	import { run, say } from './run.js';
	import { f3 } from './helpers.svelte.js';
	import C2 from './C2.svelte';

	run(9, () => afterUpdate(() => {
		say(8);
	}));
	run(11, () => beforeUpdate(() => {
		say(10);
	}));
	f3();
</script>

<C2 />
