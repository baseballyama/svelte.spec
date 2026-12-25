<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#each [] as x}{x}{:else}<p>{await get(1)}</p>{/each}
