<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(30, 1);
	onDestroy(() => {
		called('onDestroy', 31);
	});
</script>

t32;{p};
