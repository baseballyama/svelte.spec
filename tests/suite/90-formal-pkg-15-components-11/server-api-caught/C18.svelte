<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(17, 1);
	onDestroy(() => {
		called('onDestroy', 18);
	});
</script>

t19;{p};
