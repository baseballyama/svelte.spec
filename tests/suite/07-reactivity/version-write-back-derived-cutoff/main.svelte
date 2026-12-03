<script>
	let count = $state(0);
	const parity = $derived(count % 2);
	$effect(() => {
		console.log('direct ' + count);
	});
	$effect(() => {
		console.log('derived ' + parity);
	});
</script>

<button onclick={() => { count++; count--; }}>write back</button>
