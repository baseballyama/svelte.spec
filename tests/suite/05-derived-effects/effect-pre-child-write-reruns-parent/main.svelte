<script>
	let value = $state(0);

	$effect.pre(() => {
		console.log('outer');
		value;

		$effect.pre(() => {
			console.log('inner');
			value = 10;
		});
	});
</script>
