<script>
	let count = $state(0);
	let other = $state(0);
	let d = $derived(other * 10);
	$effect(() => {
		console.log('run ' + count + ' ' + other + ' ' + d);
		return () => {
			other = 7;
			console.log('teardown ' + count + ' ' + other + ' ' + d);
		};
	});
</script>

<button onclick={() => count++}>inc</button>
