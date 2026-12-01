<script>
	const stop = $effect.root(() => {
		$effect(() => {
			return () => {
				console.log('teardown');
				$effect(() => {});
			};
		});
	});
</script>

<button onclick={() => stop()}>stop</button>
