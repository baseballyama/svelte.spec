<script>
	let { x } = $props();
	let v = $state();
</script>

<svelte:element this="div" bind:paused={v}></svelte:element>
