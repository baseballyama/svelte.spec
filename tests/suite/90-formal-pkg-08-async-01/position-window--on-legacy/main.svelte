<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:window onresize={await get(f)} />
