<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#if await get(true)}<p>x</p>{/if}
