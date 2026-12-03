<script>
	let count = $state(0);

	function value(label) {
		console.log(`evaluated ${label}`);
		return count;
	}

	function make() {
		console.log('evaluated callback expression');
		return (type, value) => console.log(type, value);
	}

	$inspect(value('a'));
	$inspect(value('b')).with(make());
</script>

<button onclick={() => count++}>{count}</button>
