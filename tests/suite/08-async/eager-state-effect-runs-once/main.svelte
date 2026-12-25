<script>
	let count = $state(0);

	$effect(() => {
		console.log(`${count} ${$state.eager(count)}`);
	});
</script>

<button onclick={() => count++}>increment</button>
