<script>
	let a = $state({ x: 1 });
	function f(x = a) {
		return x;
	}
</script>
