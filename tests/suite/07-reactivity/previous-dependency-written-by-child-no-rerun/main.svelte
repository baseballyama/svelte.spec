<script>
	let step = $state(0);
	let runs = 0;

	$effect(() => {
		console.log(`run ${++runs}`);
		if (runs === 1) {
			step;
		} else {
			$effect.pre(() => {
				step = 5;
			});
		}
		return () => {};
	});
</script>

<button onclick={() => step++}>step</button>
