<script>
	let x = 0;
	let y = 0;
	$: {
		const f = () => {
			let x;
			x = y;
		};
		f();
	}
	$: y = x;
</script>

<p>{x}{y}</p>
