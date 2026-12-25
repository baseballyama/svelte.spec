<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = '';
	let o = {};
</script>

<input bind:value={async function () { return await get(value); }, (v) => (value = v)} />
