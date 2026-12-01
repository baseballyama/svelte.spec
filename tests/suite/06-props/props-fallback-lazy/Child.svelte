<script>
	let { name, value = make(name) } = $props();

	function make(name) {
		console.log(`fallback for ${name}`);
		return 'fallback';
	}
</script>

<p>{value}</p>
