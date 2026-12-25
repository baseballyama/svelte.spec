<script>
	function f(a, b = 1) {
		$inspect.trace();
		return a + b;
	}
</script>
