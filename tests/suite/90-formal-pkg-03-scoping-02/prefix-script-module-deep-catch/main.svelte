<script module>
	function f() {
		return () => {
			try {
				f();
			} catch ($x) {}
		};
	}
</script>
