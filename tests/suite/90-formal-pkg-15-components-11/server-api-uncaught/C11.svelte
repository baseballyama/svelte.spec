<svelte:options runes />

<script>
	import { onDestroy, unmount } from 'svelte';
	import { called, say } from './run.js';
	import C12 from './C12.svelte';
	onDestroy(() => {
		called('onDestroy', 24);
		unmount(C12);
		say(23, 9);
	});
	onDestroy(() => {
		called('onDestroy', 26);
		say(25, 10);
	});
</script>

t27;
