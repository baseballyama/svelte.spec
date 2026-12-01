<script>
	let count = $state(0);
	$effect(() => {
		console.log(count);
	});
</script>

<p>{count}</p>
