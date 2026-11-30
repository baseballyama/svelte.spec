<script>
	let count = $state(0);

	$effect(() => {
		console.log(`effect ${count}`);
	});
</script>

<button onclick={() => count++}>clicks: {count}</button>
