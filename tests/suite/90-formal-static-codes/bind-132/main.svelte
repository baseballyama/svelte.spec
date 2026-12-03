<script>
	let { x } = $props();
	let v = $state();
</script>

<svelte:element this="div" bind:indeterminate={v}></svelte:element>
