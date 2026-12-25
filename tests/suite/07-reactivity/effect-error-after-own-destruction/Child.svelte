<script>
	let count = $state(0);

	const destroy = $effect.root(() => {
		$effect(() => {
			if (count === 1) {
				destroy();
				throw new Error('after destroy');
			}
		});
	});

	$effect(() => {
		console.log(`later ${count}`);
	});
</script>

<button onclick={() => count++}>{count}</button>
