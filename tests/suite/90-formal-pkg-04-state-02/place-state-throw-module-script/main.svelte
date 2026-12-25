<script module>
	function f() {
		throw $state({ n: 1 });
	}
	console.log(f);
</script>
