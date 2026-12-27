<script>
	let t = $state(0);

	const stop = $effect.root(() => {
		$effect(() => {
			const n = t;
			console.log('run ' + n);
			if (n === 1) {
				stop();
				return;
			}
			return () => console.log('teardown of run ' + n);
		});
	});
</script>

<button onclick={() => t++}>t</button>
