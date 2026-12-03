<script>
	let x = 0;
	let y = 0;
	$: for (x in { y }) {}
	$: y = x;
</script>

<p>{x}{y}</p>
