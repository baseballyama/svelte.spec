<script>
	let count = $state(1);

	function double(n) {
		$inspect.trace();
		console.log(`body ${n}`);
		return n * 2;
	}

	const doubled = $derived(double(count));
</script>

<button onclick={() => count++}>{doubled}</button>
