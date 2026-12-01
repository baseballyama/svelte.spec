<script>
	$effect(() => {
		$effect(() => {
			return () => console.log('a.1 teardown');
		});
		return () => console.log('a teardown');
	});
	$effect(() => {
		return () => console.log('b teardown');
	});
</script>
