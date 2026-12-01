<script>
	let count = $state(0);

	$inspect(count);
	$inspect(count).with(console.log);
</script>

<button onclick={() => count++}>{count}</button>
