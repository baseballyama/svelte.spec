<script>
	let n = $state(0);
	const d = $derived(n >= 0 ? NaN : 1);
	$effect(() => {
		console.log('effect ' + d);
	});
</script>

<button onclick={() => n++}>inc</button>
