<script>
	const make = () => {
		console.log('default');
		return { a: 1, b: 2 };
	};

	let a = $state();
	let b = $state();
	({ p: { a, b } = make() } = {});
</script>

<p>{a}{b}</p>
