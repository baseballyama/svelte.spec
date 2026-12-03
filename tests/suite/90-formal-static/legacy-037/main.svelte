<script>
	let x = 0;
	let y = 0;
	$: {
		const f = (y) => {
			x = y;
		};
		f(1);
	}
	$: y = x;
</script>

<p>{x}{y}</p>
