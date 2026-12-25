<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{@html await get("x")}
