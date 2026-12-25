<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:document onfocusin={await get(f)} />
