<script>
	let { tag } = $props();
</script>

<svelte:element this={tag}>row <svelte:element this={tag}>{tag}</svelte:element></svelte:element>
