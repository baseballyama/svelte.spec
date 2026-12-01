<script>
	let { promise } = $props();

	$effect(() => {
		console.log('inside');
	});
</script>

<p>{await promise}</p>
