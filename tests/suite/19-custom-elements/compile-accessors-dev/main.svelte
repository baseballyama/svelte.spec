<script>
	let { a = 1 } = $props();

	$effect(() => {
		console.log('effect ' + a);
	});
</script>

<p>{a}</p>
