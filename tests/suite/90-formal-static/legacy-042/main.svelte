<script>
	let x = 0;
	let y = 0;
	$: {
		x.a++;
		y;
	}
	$: y = x;
</script>

<p>{x}{y}</p>
