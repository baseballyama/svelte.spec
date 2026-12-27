<script>
	let { a, b } = $props();
</script>

{#snippet inner(t)}<svelte:element this={t}>y</svelte:element>{/snippet}<svelte:element this={a}>{@render inner(b)}<span>{@render inner(b)}</span></svelte:element>{@render inner(b)}
