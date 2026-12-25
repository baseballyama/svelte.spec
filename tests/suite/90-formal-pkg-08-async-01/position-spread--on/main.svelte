<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<p {...await get({})}>x</p>
