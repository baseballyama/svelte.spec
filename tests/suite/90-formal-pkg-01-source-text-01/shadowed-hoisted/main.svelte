<script>
	let x = 0, y;
	function f() {
		if (x) {
			var $state = 1;
		}
		return $state;
	}
	$: y = x;
</script>

<p>text</p>
