<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = '';
	let o = {};
</script>

<p bind:this={() => value, async (v) => { value = await get(v); }}>x</p>
