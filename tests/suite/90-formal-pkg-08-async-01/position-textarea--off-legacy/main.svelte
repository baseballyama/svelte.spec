<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<textarea value={await get("x")}></textarea>
