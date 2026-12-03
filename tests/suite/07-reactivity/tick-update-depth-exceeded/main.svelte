<script>
	let count = $state(0);
	$effect(() => {
		if (count > 0) count += 1;
	});
</script>

<button onclick={() => count++}>inc</button>
