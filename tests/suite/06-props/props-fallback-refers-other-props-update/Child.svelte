<script>
	function double(n) {
		return n * 2;
	}

	let { a, b = double(a) } = $props();
</script>

<p>{a} {b}</p>
