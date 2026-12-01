<script>
	let count = $state(0);
	count = 1;
	$inspect(count);
	$inspect(count).with(() => {});
</script>

<p>{count}</p>
