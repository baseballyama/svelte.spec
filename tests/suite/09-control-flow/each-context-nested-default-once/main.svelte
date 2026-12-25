<script>
	const make = () => {
		console.log('default');
		return { a: 1, b: 2 };
	};
</script>

{#each [{}] as { p: { a, b } = make() }}<p>{a}{b}</p>{/each}
