<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#await await get(1) then x}<p>{x}</p>{/await}
