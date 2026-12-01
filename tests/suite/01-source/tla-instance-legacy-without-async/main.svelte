<svelte:options runes={false} />

<script>
	const v = await Promise.resolve(1);
</script>

<p>{v}</p>
