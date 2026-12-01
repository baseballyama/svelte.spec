<script>
	let { n } = $props();
	$effect(() => {
		console.log('child effect ' + n);
	});
	$effect.pre(() => {
		console.log('child pre ' + n);
	});
</script>
