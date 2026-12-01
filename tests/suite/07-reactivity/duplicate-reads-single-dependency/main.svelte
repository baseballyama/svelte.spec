<script>
	let count = $state(0);
	$effect(() => {
		console.log('run ' + count + count + count);
	});
</script>

<button onclick={() => count++}>inc</button>
