<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<p style:color={await get("red")}>x</p>
