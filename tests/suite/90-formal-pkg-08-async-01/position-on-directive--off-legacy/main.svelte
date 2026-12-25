<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<button on:click={await get(f)}>x</button>
