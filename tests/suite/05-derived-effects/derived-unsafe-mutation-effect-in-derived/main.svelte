<script>
	let x = $state(0);
	let y = $state(0);
	let d = $derived.by(() => {
		$effect.pre(() => {
			x = 5;
		});
		$effect.root(() => {
			y = 7;
		});
		return 1;
	});
</script>

<p>{d} {x} {y}</p>
