<script>
	let x = 0, y;
	const o = {
		async m() {
			await 1;
		}
	};
	$: y = x;
</script>

<p>text</p>
