<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = '';
	let o = {};
</script>

<p out:f={{ duration: await get(1) }}>x</p>
