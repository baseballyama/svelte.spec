<script>
	let count = $state(1);

	function label() {
		console.log('label');
		return 'double';
	}

	function double(n) {
		$inspect.trace(label());
		return n * 2;
	}

	const doubled = $derived(double(count));
</script>

<button onclick={() => count++}>{doubled}</button>
