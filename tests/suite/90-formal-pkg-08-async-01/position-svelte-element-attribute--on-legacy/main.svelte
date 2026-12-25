<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:element this="p" title={await get("t")}>x</svelte:element>
