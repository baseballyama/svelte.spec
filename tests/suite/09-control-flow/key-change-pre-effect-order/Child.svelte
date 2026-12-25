<script>
	let { value } = $props();
	const initial = value;
	$effect.pre(() => {
		console.log('pre ' + initial);
		return () => console.log('pre teardown ' + initial);
	});
	$effect(() => {
		console.log('effect ' + initial);
		return () => console.log('effect teardown ' + initial);
	});
</script>

<p>{initial}</p>
