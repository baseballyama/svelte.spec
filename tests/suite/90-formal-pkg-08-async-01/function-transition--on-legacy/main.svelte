<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = '';
	let o = {};
</script>

<p transition:f={{ g: async () => await get(1) }}>x</p>
