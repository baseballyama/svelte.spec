<script>
	let value = $state(0);
	$effect(() => {
		value = 10;
		console.log('run ' + value);
	});
</script>
