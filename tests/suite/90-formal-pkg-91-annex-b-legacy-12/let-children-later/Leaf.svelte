<svelte:options runes={false} />

<script>
	export let children = undefined;
</script>

<i>{@render children?.()}</i>
