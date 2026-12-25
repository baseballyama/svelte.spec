<script>
	let x = 0, y;
	function f($bindable) {
		return $bindable(0);
	}
	$: y = x;
</script>

<p>text</p>
