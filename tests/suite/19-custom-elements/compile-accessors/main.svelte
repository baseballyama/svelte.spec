<script>
	let { a = 1, b = 'b' } = $props();

	$effect(() => {
		console.log('effect ' + a);
	});
</script>

<p>{a} {b}</p>
