<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = $state('');
	let o = $state({});
</script>

<input bind:value={o[await get("k")]} />
