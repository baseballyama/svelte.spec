<script>
	let { run } = $props();
	$effect(() => {
		run();
	});
</script>
