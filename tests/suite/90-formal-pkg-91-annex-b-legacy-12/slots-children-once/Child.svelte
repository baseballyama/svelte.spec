<svelte:options runes={false} />

<script>
	export let children = undefined;
</script>

<p>{children}:{$$slots.default}<slot>fallback</slot></p>
