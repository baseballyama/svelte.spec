<script>
	let count = $state(0);
	const half = $derived(Math.floor(count / 2));
	const twice = $derived(half * 2);

	$effect(() => {
		console.log(twice);
	});
</script>

<button onclick={() => (count += 1)}>clicks: {count}</button>
