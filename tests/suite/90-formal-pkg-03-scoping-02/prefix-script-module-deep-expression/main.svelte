<script module>
	function f() {
		return () => {
			return function $x() {};
		};
	}
</script>
