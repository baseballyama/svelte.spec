<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log('effect ' + a + ' ' + b);
	});
</script>

<button onclick={() => { a = 1; b = 1; a = 2; b = 2; }}>write</button>
