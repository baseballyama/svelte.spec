<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = $state('');
	let o = $state({});
</script>

<p transition:f={await get({})}>x</p>
