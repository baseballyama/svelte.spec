<script>
	let { a, b = $bindable() } = $props();

	function outer() {
		const x = a;
		return () => x + a;
	}

	const fallbackCopy = b;
</script>

<p>{outer()()} {fallbackCopy}</p>
