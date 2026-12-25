<script>
	let x = 0, y;
	function f($state) {
		return () => [$state].map((a) => $state(a));
	}
	$: y = x;
</script>

<p>text</p>
