<script>
	let a = $state({ n: 1 });
	const args = [a];
	$inspect(...args);
</script>
<p>{a.n}</p>
