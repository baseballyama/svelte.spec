<script>
	let x = 0, y;
	function f() {
		try {
		} catch ($state) {}
		return $state.snapshot(1);
	}
	$: y = x;
</script>

<p>text</p>
