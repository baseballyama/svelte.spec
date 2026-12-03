<script>
	let { x } = $props();
	let v = $state();
</script>

<svelte:element this="div" bind:fullscreenElement={v}></svelte:element>
