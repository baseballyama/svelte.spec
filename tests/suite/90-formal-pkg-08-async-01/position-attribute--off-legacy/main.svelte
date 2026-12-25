<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<p title={await get("t")}>x</p>
