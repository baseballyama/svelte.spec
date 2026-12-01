<script>
	let { value = make() } = $props();

	function make() {
		console.log('make');
		return { label: 'fallback' };
	}

	const seen = new Set();
	const record = (v) => (seen.add(v), seen.size);
</script>

<p>{value.label} {record(value)}</p>
