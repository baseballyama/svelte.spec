<script>
	let s = $state(0);
	const d = $derived(s * 2);

	$effect(() => {
		console.log(d);
		if (d === 0) {
			$effect.root(() => {
				$effect.pre(() => {
					s = 1;
				});
			});
		}
	});
</script>
