<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log('effect ' + a);
		return () => {
			console.log('teardown ' + b);
		};
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
