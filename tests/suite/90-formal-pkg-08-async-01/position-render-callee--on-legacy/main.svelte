<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#snippet s(x)}<p>{x}</p>{/snippet}
{@render (await get(s))(1)}
