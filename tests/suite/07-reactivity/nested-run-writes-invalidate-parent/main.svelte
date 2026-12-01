<script>
	let y = $state(0);
	let done = false;
	$effect(() => {
		console.log('P ' + y);
		$effect.pre(() => {
			if (!done) {
				done = true;
				y = 1;
			}
		});
	});
</script>

<p>{y}</p>
