<script>
	let x = 0;
	let y = 0;
	$: {
		function g() {
			let x = 0;
			x++;
		}
		g(y);
	}
	$: y = x;
</script>

<p>{x}{y}</p>
