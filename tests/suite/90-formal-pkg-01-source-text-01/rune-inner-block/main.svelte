<script>
	let x = 0, y;
	function f() {
		return [($state) => $state, $state.snapshot(1)];
	}
	$: y = x;
</script>

<p>text</p>
