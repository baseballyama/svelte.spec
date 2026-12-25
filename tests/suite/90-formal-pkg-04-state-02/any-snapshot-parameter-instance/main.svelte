<script>
	function f(a = $state.snapshot({ n: 1 })) {
		return a;
	}
	f();
</script>
