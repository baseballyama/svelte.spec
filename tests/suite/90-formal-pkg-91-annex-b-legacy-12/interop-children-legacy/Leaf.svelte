<svelte:options runes={true} />

<script>
	let { children } = $props();
</script>

<i>{@render children?.()}</i>
