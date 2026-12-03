<script>
	let obj = {};
	let x = 0;
	let y = 0;
	$: {
		obj[x] = 1;
		console.log('R', y, x);
	}
	$: y = (console.log('Y'), 2);
	$: x = (console.log('X'), 1);
</script>

<p>{x} {y}</p>
