<script>
	let count = $state(0);
	$effect(() => {
		console.log('effect ' + count);
		if (count === 1) throw new Error('effect failed');
	});
</script>

<button onclick={() => count++}>inc</button>
