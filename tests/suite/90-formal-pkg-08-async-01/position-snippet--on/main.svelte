<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#snippet s()}<p>{await get(1)}</p>{/snippet}
{@render s()}
