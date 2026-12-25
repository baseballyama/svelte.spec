<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<p>{(f(), await get(1))}</p>
