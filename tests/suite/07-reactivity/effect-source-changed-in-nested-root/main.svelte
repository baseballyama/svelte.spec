<script>
	let s = $state(0);

	$effect(() => {
		console.log(s);
		if (s === 0) {
			$effect.root(() => {
				$effect.pre(() => {
					s = 1;
				});
			});
		}
	});
</script>
