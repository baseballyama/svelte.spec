<script>
	let count = $state(0);
	const destroy = $effect.root(() => {
		$effect(() => {
			const seen = count;
			return () => console.log('teardown saw ' + seen + ' reads ' + count);
		});
	});
</script>

<button onclick={() => { count = 5; destroy(); }}>destroy</button>
