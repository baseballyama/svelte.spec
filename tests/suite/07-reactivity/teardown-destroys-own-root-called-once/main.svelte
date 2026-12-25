<script>
	let count = $state(0);

	const destroy = $effect.root(() => {
		$effect(() => {
			console.log('run ' + count);
			return () => {
				console.log('teardown');
				destroy();
			};
		});
	});
</script>

<button onclick={() => count++}>inc</button>
