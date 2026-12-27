<svelte:options runes={false} />

<script>
	export let children = undefined;
</script>

<p>{@render children()}</p>
