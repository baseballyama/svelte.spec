<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(5, 1);
	onDestroy(() => {
		called('onDestroy', 6);
	});
</script>

t7;{p};
