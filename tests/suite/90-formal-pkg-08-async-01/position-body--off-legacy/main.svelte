<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:body onfocusin={await get(f)} />
