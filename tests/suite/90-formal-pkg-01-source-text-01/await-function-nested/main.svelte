<script>
	let x = 0, y;
	function f() {
		return async () => {
			await 1;
		};
	}
	$: y = x;
</script>

<p>text</p>
