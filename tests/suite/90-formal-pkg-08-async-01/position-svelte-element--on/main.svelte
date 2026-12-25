<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:element this={await get("p")}>x</svelte:element>
