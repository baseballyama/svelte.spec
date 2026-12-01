<script>
	$effect(() => {
		console.log('mount');
		return () => console.log('teardown');
	});
</script>

<i>logger</i>
