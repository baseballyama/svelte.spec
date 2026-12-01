<svelte:options namespace="svg" />

<script>
	let { tag } = $props();
</script>

<svelte:element this={tag}></svelte:element>
