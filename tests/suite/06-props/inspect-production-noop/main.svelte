<script>
	let count = $state(0);

	function value(label) {
		console.log(`evaluated ${label}`);
		return count;
	}

	$inspect(value('a'));
	$inspect(value('b')).with((type, value) => console.log(type, value));
</script>

<button onclick={() => count++}>{count}</button>
