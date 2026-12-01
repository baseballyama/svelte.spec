<script>
	const object = { a: 1 };
	const items = $state([object]);

	function search() {
		console.log(items.includes(object), items.indexOf(object), items.lastIndexOf(object), items.includes(items[0]));
	}
</script>

<button onclick={search}>search</button>
