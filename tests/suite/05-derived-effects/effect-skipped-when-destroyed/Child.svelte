<script>
	let { n } = $props();
	$effect(() => {
		const v = n;
		console.log('effect ' + v);
		return () => console.log('teardown ' + v);
	});
</script>
