<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		const x = a;
		console.log('outer ' + x);
		$effect(() => {
			const y = b;
			console.log('inner ' + x + ' ' + y);
			return () => console.log('inner teardown ' + x + ' ' + y);
		});
		return () => console.log('outer teardown ' + x);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
