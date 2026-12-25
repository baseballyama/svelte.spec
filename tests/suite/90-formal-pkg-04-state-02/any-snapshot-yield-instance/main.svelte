<script>
	function* f() {
		yield $state.snapshot({ n: 1 });
	}
	f();
</script>
