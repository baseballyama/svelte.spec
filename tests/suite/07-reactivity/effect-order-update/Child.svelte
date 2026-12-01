<script>
	let { count } = $props();
	$effect.pre(() => {
		console.log('child pre ' + count);
		return () => console.log('child pre teardown');
	});
	$effect(() => {
		console.log('child effect ' + count);
		return () => console.log('child effect teardown');
	});
	$effect(() => {
		console.log('child effect2 ' + count);
		return () => console.log('child effect2 teardown');
	});
	console.log('child script');
</script>

<span>{count}</span>
