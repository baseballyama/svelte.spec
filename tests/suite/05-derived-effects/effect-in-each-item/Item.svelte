<script>
	let { item } = $props();
	$effect(() => {
		console.log('effect ' + item);
		return () => console.log('teardown ' + item);
	});
</script>
