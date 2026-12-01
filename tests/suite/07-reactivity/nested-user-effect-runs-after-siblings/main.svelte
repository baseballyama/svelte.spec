<script>
	$effect(() => {
		console.log('A');
		$effect(() => console.log('A1'));
	});
	$effect(() => console.log('B'));
</script>
