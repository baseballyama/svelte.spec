<script>
	let count = $state(0);
	const d = $derived.by(() => {
		console.log('evaluate');
		return count + count + count;
	});
	$effect(() => {
		console.log('effect ' + d + ' ' + d);
	});
</script>

<button onclick={() => count++}>inc</button>
