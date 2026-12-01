<script>
	let count = $state(0);
	let doubled = $derived(count * 2);
	$effect(() => {
		console.log('run ' + count + ' ' + doubled);
		return () => console.log('teardown ' + count + ' ' + doubled);
	});
</script>

<button onclick={() => count++}>inc</button>
