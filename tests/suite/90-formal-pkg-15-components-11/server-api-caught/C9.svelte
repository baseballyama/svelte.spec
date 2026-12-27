<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(26, 1);
	onDestroy(() => {
		called('onDestroy', 27);
	});
</script>

t28;{p};
