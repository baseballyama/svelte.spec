<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(39, 1);
	onDestroy(() => {
		called('onDestroy', 40);
	});
</script>

t41;{p};
