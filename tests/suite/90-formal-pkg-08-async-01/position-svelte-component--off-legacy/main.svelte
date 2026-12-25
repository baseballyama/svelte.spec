<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:component this={await get(null)} />
