<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = '';
	let o = {};
</script>

<p transition:f|global={await get({})}>x</p>
