<script>
	let { n } = $props();
	$effect(() => {
		const value = n;
		console.log('effect ' + value);
		return () => console.log('teardown ' + value);
	});
</script>
