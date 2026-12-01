<script>
	const x = 1;
	function f() {
		({ a: { x } } = { a: { x: 2 } });
	}
</script>
