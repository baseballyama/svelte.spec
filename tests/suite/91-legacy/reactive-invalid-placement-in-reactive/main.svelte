<script>
	let y;
	$: {
		const f = () => {
			$: y = 1;
		};
		f();
	}
</script>

{y}
