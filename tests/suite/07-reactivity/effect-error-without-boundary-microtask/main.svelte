<script>
	let count = $state(0);
	let other = $state(0);
	// the derived throws state_unsafe_mutation once count is 1; the effect that reads it rethrows it
	const d = $derived.by(() => {
		if (count === 1) other = 1;
		return count;
	});
	$effect(() => {
		console.log('effect ' + d);
	});
</script>

<button onclick={() => count++}>inc</button>
