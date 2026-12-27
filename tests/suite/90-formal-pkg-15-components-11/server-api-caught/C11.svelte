<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(34, 1);
	onDestroy(() => {
		called('onDestroy', 35);
	});
</script>

t36;{p};
