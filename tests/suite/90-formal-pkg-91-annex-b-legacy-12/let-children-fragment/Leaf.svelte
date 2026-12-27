<svelte:options runes={true} />

<script>
	let { children } = $props();
</script>

<p>{@render children?.()}</p>
