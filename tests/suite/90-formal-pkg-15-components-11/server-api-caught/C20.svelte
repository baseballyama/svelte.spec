<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(43, 1);
	onDestroy(() => {
		called('onDestroy', 44);
	});
</script>

t45;{p};
