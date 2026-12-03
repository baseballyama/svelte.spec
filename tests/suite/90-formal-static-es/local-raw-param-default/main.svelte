<script>
	let a = $state.raw({ x: 1 });
	function f(x = a) {
		return x;
	}
</script>
