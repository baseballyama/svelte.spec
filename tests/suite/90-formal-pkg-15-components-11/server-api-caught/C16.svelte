<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(47, 1);
	onDestroy(() => {
		called('onDestroy', 48);
	});
</script>

t49;{p};
