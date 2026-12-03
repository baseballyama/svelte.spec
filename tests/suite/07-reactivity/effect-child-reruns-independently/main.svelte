<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log('parent ' + a);
		$effect(() => {
			console.log('child ' + b);
			return () => console.log('child teardown');
		});
	});
</script>

<button onclick={() => b++}>b</button>
