<script>
	let x = 0;
	let y;
	$: y = x;
	$: if (y) {
		console.debug(y);
	}
	$: {
		const f = () => {
			$$: x = 1;
		};
		f();
	}
</script>

{y}
