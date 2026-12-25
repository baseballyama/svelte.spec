<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<p style:color="r{await get("ed")}">x</p>
