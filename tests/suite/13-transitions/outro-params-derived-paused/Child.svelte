<script>
	let { n } = $props();
	let duration = $derived(n * 10);

	function t(node, duration) {
		console.log('out ' + duration);
		return { duration };
	}
</script>

<p out:t={duration}>{duration}</p>
