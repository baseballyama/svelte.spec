<script>
	let count = $state(0);
	$effect(() => {
		console.log('effect ' + count);
	});
</script>

<button onclick={() => { count++; count--; }}>write back</button>
