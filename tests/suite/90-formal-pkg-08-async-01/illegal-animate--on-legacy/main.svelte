<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = '';
	let o = {};
</script>

{#each [1] as x (x)}<p animate:f={await get({})}>{x}</p>{/each}
