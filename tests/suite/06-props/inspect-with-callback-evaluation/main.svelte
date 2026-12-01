<script>
	let count = $state(0);

	function make() {
		console.log('callback expression');
		return (type, value) => console.log(type, value);
	}

	function arg() {
		console.log('inspected expression');
		return count;
	}

	$inspect(arg()).with(make());
</script>

<button onclick={() => count++}>{count}</button>
