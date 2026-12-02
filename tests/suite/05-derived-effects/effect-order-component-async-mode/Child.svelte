<script>
	let { n } = $props();
	$effect(() => {
		console.log('child', n);
	});
</script>
