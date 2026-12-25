<script>
	function f() {
		function a() {}
		return () => {
			function a() {}
		};
	}
</script>
