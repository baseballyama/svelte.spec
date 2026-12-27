<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(1, 1);
	onDestroy(() => {
		called('onDestroy', 2);
	});
</script>

t3;{p};
