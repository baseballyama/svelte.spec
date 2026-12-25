<script>
	let x = 0, y;
	const o = {
		m($state) {
			return typeof $state;
		}
	};
	$: y = x;
</script>

<p>text</p>
