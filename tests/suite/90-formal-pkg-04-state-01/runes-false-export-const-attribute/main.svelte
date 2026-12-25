<svelte:options runes={false} />

<script>
	export const y = $derived(1);
</script>

<p>{typeof y}</p>
