<script>
	let x = 0;
	let y = 0;
	$: {
		const f = () => {
			let y = 1;
			x = y;
		};
		f();
	}
	$: y = x;
</script>

<p>{x}{y}</p>
