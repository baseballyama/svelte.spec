<script>
	function f() {
		throw $state.snapshot({ n: 1 });
	}
	console.log(f);
</script>
