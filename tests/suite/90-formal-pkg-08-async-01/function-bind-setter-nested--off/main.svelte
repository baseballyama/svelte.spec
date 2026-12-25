<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = $state('');
	let o = $state({});
</script>

<input bind:value={() => value, (v) => { const g = async () => { value = await get(v); }; g(); }} />
