<script module>
	function* f() {
		yield $state({ n: 1 });
	}
	f();
</script>
