<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<p>{1 + (await get(1))}</p>
