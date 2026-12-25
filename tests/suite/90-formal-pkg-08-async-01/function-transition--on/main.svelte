<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = $state('');
	let o = $state({});
</script>

<p transition:f={{ g: async () => await get(1) }}>x</p>
