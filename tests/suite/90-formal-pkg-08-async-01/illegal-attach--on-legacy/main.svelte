<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = '';
	let o = {};
</script>

<p {@attach await get(f)}>x</p>
