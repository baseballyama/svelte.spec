<svelte:options runes />

<script>
	import { hydrate, onDestroy } from 'svelte';
	import { called, host, opened, say } from './run.js';
	import C6 from './C6.svelte';
	onDestroy(() => {
		called('onDestroy', 10);
		say(9, 4);
	});
	opened(12, hydrate(C6, { target: host(12, true), props: { p: 0 } }));
	say(13, 5);
</script>
