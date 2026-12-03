<script>
	let { x } = $props();
	let v = $state();
</script>

<svelte:element this="div" bind:naturalWidth={v}></svelte:element>
