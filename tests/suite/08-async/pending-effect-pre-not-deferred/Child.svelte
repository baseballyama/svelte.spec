<script>
	let { count, promise } = $props();

	$effect.pre(() => {
		console.log('pre ' + count);
	});

	$effect(() => {
		console.log('effect ' + count);
	});
</script>

<p>{await promise}</p>
