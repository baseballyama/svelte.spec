<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#await get(1) then x}<p>{x}{await get(1)}</p>{/await}
