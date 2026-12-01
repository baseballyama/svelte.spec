<script>
	let { n, setter } = $props();
	$effect.pre(() => {
		console.log('child pre ' + n);
		setter(n * 10);
	});
	$effect(() => {
		console.log('child effect ' + n);
	});
</script>
