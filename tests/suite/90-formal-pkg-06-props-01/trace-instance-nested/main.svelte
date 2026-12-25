<script>
	function f() {
		return [1].map((x) => {
			$inspect.trace();
			return x;
		});
	}
</script>
