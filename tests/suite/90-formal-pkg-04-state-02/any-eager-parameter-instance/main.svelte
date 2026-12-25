<script>
	function f(a = $state.eager({ n: 1 })) {
		return a;
	}
	f();
</script>
