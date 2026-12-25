<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#if f}{@const x = await get(1)}<p>{x}</p>{/if}
