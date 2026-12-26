<svelte:options runes={false} />

<script>
	import { beforeUpdate } from 'svelte';
	import { run, say } from './run.js';
	import { f2 } from './helpers.svelte.js';

	run(8, () => beforeUpdate(() => {
		say(7);
	}));
	f2();
</script>
