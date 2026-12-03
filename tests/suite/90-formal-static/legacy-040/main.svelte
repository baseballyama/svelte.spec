<script>
	let x = 0;
	let y = 0;
	$: for (const k of [y]) {
		x = k;
	}
	$: y = x;
</script>

<p>{x}{y}</p>
