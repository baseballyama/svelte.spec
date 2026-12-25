<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:element this="p" {...await get({})}>x</svelte:element>
