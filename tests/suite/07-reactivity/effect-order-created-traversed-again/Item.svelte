<script>
	let { i, version } = $props();

	$effect(() => {
		console.log(`${i}: ${version}`);
	});
</script>
