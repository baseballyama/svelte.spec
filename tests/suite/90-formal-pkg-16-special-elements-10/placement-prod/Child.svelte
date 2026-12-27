<script>
	let { a, b } = $props();
</script>

<svelte:element this={a}><svelte:element this={b}>x</svelte:element></svelte:element>
