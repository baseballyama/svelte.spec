<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = '';
	let o = {};
</script>

<input bind:value={() => value, async (v) => { if (v) { value = await get(v); } }} />
