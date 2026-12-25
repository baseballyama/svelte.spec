<script>
	function f() {
		throw $state.eager({ n: 1 });
	}
	console.log(f);
</script>
