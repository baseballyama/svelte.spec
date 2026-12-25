<script>
	function f() {
		throw $state.raw({ n: 1 });
	}
	console.log(f);
</script>
