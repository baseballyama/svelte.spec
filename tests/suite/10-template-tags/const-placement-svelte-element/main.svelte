<script>
	let tag = $state('div');
</script>

<svelte:element this={tag}>
	{@const x = 1}
	{x}
</svelte:element>
