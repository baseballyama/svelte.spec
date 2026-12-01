<script>
	let count = $state(1);
	let positive = $derived.by(() => {
		console.log('evaluate');
		return count > 0;
	});
	$effect(() => {
		console.log('effect ' + positive);
	});
</script>

<button onclick={() => { count++; }}>inc</button>
<button onclick={() => { count = -1; }}>negate</button>
