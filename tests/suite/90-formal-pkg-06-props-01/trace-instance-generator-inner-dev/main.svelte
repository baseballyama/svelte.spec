<script>
	function* f() {
		yield () => {
			$inspect.trace();
		};
	}
</script>
