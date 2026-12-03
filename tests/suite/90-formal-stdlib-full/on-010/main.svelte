<script>
	import { on } from 'svelte/events';
	const nodes = [];
	$effect(() => {
		const offs = [];

		return () => offs.forEach((off) => off());
	});
</script>

<div data-i="0" bind:this={nodes[0]} onclick={(e) => { console.log('del 0'); e.stopPropagation(); }}></div>
