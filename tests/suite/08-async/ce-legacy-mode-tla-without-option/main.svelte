<svelte:options runes={false} />

<script>
	let value = await Promise.resolve(1);
</script>

<p>{value}</p>
