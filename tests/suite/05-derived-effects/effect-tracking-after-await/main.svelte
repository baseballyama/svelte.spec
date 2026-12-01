<script>
	$effect(async () => {
		console.log('before', $effect.tracking());
		await Promise.resolve();
		console.log('after', $effect.tracking());
	});
</script>
