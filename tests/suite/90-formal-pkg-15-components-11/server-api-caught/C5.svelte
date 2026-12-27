<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	let { p } = $props();
	say(13, 1);
	onDestroy(() => {
		called('onDestroy', 14);
	});
</script>

t15;{p};
