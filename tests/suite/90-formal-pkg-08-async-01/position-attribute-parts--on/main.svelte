<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<p title="a {await get("t")} b">x</p>
