<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = $state('');
	let o = $state({});
</script>

<input bind:value={() => value, (v) => { async function g() { value = await get(v); } g(); }} />
