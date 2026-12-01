<script>
	let count = $state(0);
	let large = $derived(count > 2);
	$effect(() => {
		console.log('large', large);
	});
</script>

<button onclick={() => count++}>{count}</button>
