<script>
	console.log('child init');
	$effect(() => {
		console.log('child effect');
		return () => console.log('child teardown');
	});
</script>
