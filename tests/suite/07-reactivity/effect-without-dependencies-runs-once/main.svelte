<script>
	let count = $state(0);
	$effect(() => {
		console.log('once');
		return () => console.log('teardown');
	});
</script>

<button onclick={() => count++}>{count}</button>
