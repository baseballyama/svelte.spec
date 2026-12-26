<script>
	let show = $state(true);
	let x = $state(0);
	let d = $derived.by(() => {
		$effect(() => {
			console.log('with teardown ' + x);
			return () => console.log('teardown');
		});
		$effect(() => {
			console.log('without teardown ' + x);
		});
		return 1;
	});
	$effect(() => {
		if (show) d;
	});
</script>

<button onclick={() => (show = !show)}>toggle</button>
