<script>
	function* f() {
		yield $state.eager({ n: 1 });
	}
	f();
</script>
