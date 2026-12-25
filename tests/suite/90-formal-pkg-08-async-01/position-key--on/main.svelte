<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#key await get(1)}<p>x</p>{/key}
