<script>
	let step = $state(0);
	let runs = 0;

	$effect(() => {
		runs++;
		if (runs === 2) {
			$effect.pre(() => {
				step = 5;
			});
		}
		console.log(`run ${runs} ${step}`);
	});
</script>

<button onclick={() => step++}>step</button>
