<script>
	let x = 0;
	$: console.log('A', x);
	$: console.log('B');
	$: {
		console.log('C');
		x = 1;
	}
</script>

<p>{x}</p>
