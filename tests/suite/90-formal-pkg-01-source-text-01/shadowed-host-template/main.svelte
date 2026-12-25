<script>
	let x = 0, y;
	$: y = x;
</script>

{[1].map(($host) => $host + 1)}
