<script>
	const make = () => {
		console.log('default');
		return { a: 1, b: 2 };
	};

	let { p: { a, b } = make() } = $state({});
</script>

<p>{a}{b}</p>
