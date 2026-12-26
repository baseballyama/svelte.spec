<script>
	const tag = $derived(await Promise.resolve('b'));
</script>

<svelte:element this={tag}>content</svelte:element>
