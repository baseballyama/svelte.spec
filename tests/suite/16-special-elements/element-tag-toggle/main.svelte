<script>
	let tag = $state(null);
</script>

<svelte:element this={tag}>content</svelte:element>
<button onclick={() => (tag = tag ? null : 'em')}>toggle</button>
