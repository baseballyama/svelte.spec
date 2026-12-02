<script>
	let count = $state(0);

	$effect.pre(() => {
		const doubled = count * 2;
		$effect(() => {
			console.log({ count, doubled });
		});
	});
</script>

<button onclick={() => (count += 1)}>clicks: {count}</button>
