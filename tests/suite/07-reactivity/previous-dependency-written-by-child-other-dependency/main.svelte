<script>
	let step = $state(0);
	let other = $state(0);
	let runs = 0;

	$effect(() => {
		console.log(`run ${++runs}`);
		if (runs === 1) {
			step;
		} else {
			other;
			$effect.pre(() => {
				step = 5;
			});
		}
	});
</script>

<button onclick={() => step++}>step</button>
<button onclick={() => other++}>other</button>
