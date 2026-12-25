<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<p class:a={await get(true)}>x</p>
