<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:boundary onerror={await get(f)}><p>x</p></svelte:boundary>
