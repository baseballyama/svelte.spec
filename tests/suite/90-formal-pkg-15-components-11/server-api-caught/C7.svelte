<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(21, 1);
	onDestroy(() => {
		called('onDestroy', 22);
	});
</script>

t23;{p};
