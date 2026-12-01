<script>
	let n = $state(0);
	$effect(() => {
		console.log(n);
		if (n < 3) n++;
	});
</script>

<p>{n}</p>
