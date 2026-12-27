<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(9, 1);
	onDestroy(() => {
		called('onDestroy', 10);
	});
</script>

t11;{p};
