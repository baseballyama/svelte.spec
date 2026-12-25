<script>
	function* f() {
		yield $state.raw({ n: 1 });
	}
	f();
</script>
