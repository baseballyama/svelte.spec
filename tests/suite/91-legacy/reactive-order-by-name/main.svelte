<script>
	let x = 1;
	$: console.log('r2', x);
	$: {
		const f = () => {
			let x;
			x = 5;
			return x;
		};
		console.log('r1', f());
	}
</script>
