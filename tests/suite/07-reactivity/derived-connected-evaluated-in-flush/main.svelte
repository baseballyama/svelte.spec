<script>
	let count = $state(0);
	let d = $derived.by(() => {
		console.log('evaluate ' + count);
		return count;
	});
	$effect(() => {
		console.log('effect ' + d);
	});
</script>

<button onclick={() => { count++; console.log('written'); }}>inc</button>
