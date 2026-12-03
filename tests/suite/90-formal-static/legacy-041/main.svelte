<script>
	let x = 0;
	let y = 0;
	$: x += y;
	$: y = x;
</script>

<p>{x}{y}</p>
