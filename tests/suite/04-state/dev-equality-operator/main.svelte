<script>
	const object = { a: 1 };
	const proxy = $state(object);
	const other = $state({ b: 1 });

	function compare() {
		console.log(proxy === object, proxy !== object, proxy == object, proxy != object, proxy === other, proxy === proxy);
	}
</script>

<button onclick={compare}>compare</button>
