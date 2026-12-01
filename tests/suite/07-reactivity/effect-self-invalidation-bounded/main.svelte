<script>
	let count = $state(0);
	$effect(() => {
		if (count < 3) count++;
		console.log('run ' + count);
	});
</script>

<p>{count}</p>
