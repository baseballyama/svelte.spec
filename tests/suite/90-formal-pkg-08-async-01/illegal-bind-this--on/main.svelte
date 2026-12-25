<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = $state('');
	let o = $state({});
</script>

<p bind:this={() => value, async (v) => { value = await get(v); }}>x</p>
