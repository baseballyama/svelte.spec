<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#each await get([1]) as item}<p>{item}</p>{/each}
