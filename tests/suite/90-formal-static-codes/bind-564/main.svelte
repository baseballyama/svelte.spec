<script>
	let { x } = $props();
	let v = $state();
</script>

<svelte:element this="div" bind:activeElement={v}></svelte:element>
