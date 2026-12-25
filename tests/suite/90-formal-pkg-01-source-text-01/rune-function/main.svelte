<script>
	let x = 0, y;
	function f() {
		return () => $effect.tracking();
	}
	$: y = x;
</script>

<p>text</p>
