<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#if !f}<p>x</p>{:else if await get(true)}<p>y</p>{/if}
